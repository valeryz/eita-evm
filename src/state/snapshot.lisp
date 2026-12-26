;;;; snapshot.lisp — the binary state snapshot (docs/state-snapshot-format.md): writers,
;;;; mmap reader, verification, and `compose-range`, the one merge over a stack.
;;;;
;;;; A snapshot is the flat state after block N, in a directory published atomically:
;;;;   snap-N/accounts.dat  account records sorted by their key
;;;;          storage.dat   slot records sorted by (account key, slot key) (value never 0)
;;;;          code.dat      variable records sorted by codehash
;;;;          code.idx      (codehash, offset) of every code record   (derived; lookups)
;;;;          MANIFEST.sexp counts, per-file sizes and FNV-1a 64, the content hash
;;;; Each file but the manifest starts with a 4096-byte header (format doc), so data is
;;;; page-aligned and the reader can mmap it. Everything big-endian; keys sort by memcmp.
;;;;
;;;; Records are keyed by hashed key (format version 2): 128 B accounts keyed by
;;;; keccak(addr), 96 B slots keyed by keccak(addr) ‖ keccak(slot), the trie's own order, so
;;;; every subtrie is one range of records. The writer takes records in key order and
;;;; persists the fences it builds in the same pass (accounts.fnc, storage.fnc), which the
;;;; reader loads. Version 1 (raw keys, a merge writer, fences built at open) is no longer
;;;; read: `snap-open` refuses it.
;;;;
;;;; A LAYER (layer-P-N/, docs/layered-snapshots.md) is the same file set holding only
;;;; what blocks P+1..N changed, over a base snap-B/ and the layers below it: one account
;;;; record per address it mentions, always with the fields (flag bit 0 = the RAM's
;;;; existence mark, bit 2 = the storage was WIPED), and slot records that may be 0 (a
;;;; tombstone). Readers look a key up through the stack newest layer first; every merge
;;;; of sources (a key range of the layers and the base, newest first) is `compose-range`
;;;; (Lean `composeRuns`, Evm.Persist.Layered Part E).
;;;;
;;;; Standalone: no libeita, no replay code (the importer, the root checker and the
;;;; tests load it alone). Codehashes and hashed keys are passed in, never computed here.

(in-package #:eita.state.snapshot)

(defconstant +header+ 4096)
(defconstant +acct-rec-2+ 128)         ; v2: hkey 32 · addr 20 · flags 4 · nonce 8 · balance 32 · codehash 32
(defconstant +slot-rec-2+ 96)          ; v2: haddr 32 · hslot 32 · value 32
(defconstant +flag-exists-empty+ 1)  ; base: empty and present; layer: the RAM existence mark
(defconstant +flag-wiped+ 4)         ; layer: the address's storage below was removed

(defparameter +empty-code-hash+
  #xc5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470
  "keccak256 of the empty byte string: the codehash of an account without code.")

;;; ---------------------------------------------------------------- byte helpers

(declaim (inline put-be))
(defun put-be (buf pos n width)
  "Write the non-negative integer N as WIDTH big-endian bytes at BUF[POS] (signal when it
   does not fit: a field is never truncated)."
  (declare (type (simple-array (unsigned-byte 8) (*)) buf) (type fixnum pos width)
           (optimize (speed 3) (safety 0)))
  (unless (and (integerp n) (>= n 0) (<= (integer-length n) (* 8 width)))
    (error "snapshot: ~A does not fit a ~D-byte field" n width))
  (if (typep n '(unsigned-byte 62))
      (let ((x n))
        (declare (type (unsigned-byte 62) x))
        (loop for i of-type fixnum from (+ pos width -1) downto pos
              do (setf (aref buf i) (logand x #xff) x (ash x -8))))
      ;; bignum: 8-byte words, least significant first, peeled off with a constant
      ;; mask and shift. (A variable-position (ldb (byte 64 (* 64 w)) n) here is
      ;; miscompiled by SBCL 2.6.0 on x86-64 at this policy: it wrote wrong words.)
      (let ((x n))
        (loop for w of-type fixnum from 0 below (ceiling width 8)
              do (let ((word (logand x #xFFFFFFFFFFFFFFFF)))
                   (declare (type (unsigned-byte 64) word))
                   (loop for b of-type fixnum from 0 below 8
                         for i of-type fixnum = (- (+ pos width -1) (* 8 w) b)
                         when (>= i pos) do (setf (aref buf i) (logand (ash word (* -8 b)) #xff)))
                   (setf x (ash x -64)))))))

(defun int->octets (n width)
  (let ((v (make-array width :element-type '(unsigned-byte 8))))
    (put-be v 0 n width) v))

(defun octets->int (v &optional (start 0) (end (length v)))
  (let ((n 0))
    (loop for i from start below end do (setf n (logior (ash n 8) (aref v i))))
    n))

(declaim (inline sap-be))
(defun sap-be (sap off width)
  "The WIDTH-byte big-endian integer at SAP+OFF."
  (declare (type fixnum off width) (optimize (speed 3) (safety 0)))
  (if (<= width 7)
      (let ((x 0))
        (declare (type (unsigned-byte 62) x))
        (dotimes (i width x) (setf x (logior (ash x 8) (sb-sys:sap-ref-8 sap (+ off i))))))
      (let ((n 0))
        ;; 7-byte (56-bit) fixnum chunks
        (loop with i of-type fixnum = 0
              while (< i width)
              do (let* ((k (min 7 (- width i))) (x 0))
                   (declare (type fixnum k) (type (unsigned-byte 62) x))
                   (dotimes (j k) (setf x (logior (ash x 8) (sb-sys:sap-ref-8 sap (+ off i j)))))
                   (setf n (logior (ash n (* 8 k)) x))
                   (incf i k)))
        n)))

(defun fnv64-sap (h sap start end)
  (declare (type (unsigned-byte 64) h) (type fixnum start end) (optimize (speed 3) (safety 0)))
  (loop for i of-type fixnum from start below end
        do (setf h (logand #xFFFFFFFFFFFFFFFF (* (logxor h (sb-sys:sap-ref-8 sap i)) #x100000001b3))))
  h)

(defun fnv64-buf (h buf start end)
  (declare (type (unsigned-byte 64) h) (type (simple-array (unsigned-byte 8) (*)) buf)
           (type fixnum start end) (optimize (speed 3) (safety 0)))
  (loop for i of-type fixnum from start below end
        do (setf h (logand #xFFFFFFFFFFFFFFFF (* (logxor h (aref buf i)) #x100000001b3))))
  h)

(defconstant +fnv-init+ #xcbf29ce484222325)

;;; ---------------------------------------------------------------- paths

(defun hardware-threads ()
  "The machine's hardware thread count (nproc, else sysctl hw.ncpu, else 4)."
  (flet ((ask (prog args)
           (ignore-errors
             (parse-integer (with-output-to-string (s) (sb-ext:run-program prog args :search t :output s :error nil))
                            :junk-allowed t))))
    (or (ask "nproc" '()) (ask "sysctl" '("-n" "hw.ncpu")) 4)))

(defun as-dir (p)
  "P as a directory pathname, whether or not it was written with a trailing slash."
  (let ((s (namestring p)))
    (pathname (if (and (plusp (length s)) (char= (char s (1- (length s))) #\/)) s (concatenate 'string s "/")))))

(defun snap-path (dir n) (merge-pathnames (format nil "snap-~D/" n) (pathname dir)))
(defun snap-tmp-path (dir n) (merge-pathnames (format nil ".tmp-snap-~D/" n) (pathname dir)))
(defun layer-path (dir p n) (merge-pathnames (format nil "layer-~D-~D/" p n) (pathname dir)))
(defun layer-tmp-path (dir p n) (merge-pathnames (format nil ".tmp-layer-~D-~D/" p n) (pathname dir)))

(defun fsync-path (path)
  (let ((fd (sb-posix:open (namestring path) sb-posix:o-rdonly)))
    (unwind-protect (sb-posix:fsync fd) (sb-posix:close fd))))

(defun delete-tree (path)
  "rm -rf PATH in process: no child, so no fork of this many-GB image per directory. Never
   follows a symlink (PATH itself included: a link loses only its link); a missing PATH is
   no error; any other error is logged, never signalled, and the rest is still deleted."
  (labels ((rm (p)
             (handler-case
                 (let ((st (handler-case (sb-posix:lstat p) (sb-posix:syscall-error () nil))))
                   (cond ((null st))
                         ((/= (logand (sb-posix:stat-mode st) sb-posix:s-ifmt) sb-posix:s-ifdir) (sb-posix:unlink p))
                         (t (dolist (n (let ((d (sb-posix:opendir p)))
                                         (unwind-protect
                                              (loop for e = (sb-posix:readdir d) until (sb-alien:null-alien e)
                                                    for n = (sb-posix:dirent-name e)
                                                    unless (member n '("." "..") :test #'string=) collect n)
                                           (sb-posix:closedir d))))
                              (rm (format nil "~A/~A" p n)))
                            (sb-posix:rmdir p))))
               (error (e) (format *error-output* "~&delete-tree ~A: ~A~%" p e)))))
    (rm (string-right-trim "/" (namestring path)))))

;;; ---------------------------------------------------------------- writer streams

(defconstant +wbuf+ (* 4 1024 1024))

(defstruct (out (:constructor %make-out))
  stream (buf (make-array +wbuf+ :element-type '(unsigned-byte 8)) :type (simple-array (unsigned-byte 8) (*)))
  (pos 0 :type fixnum) (h +fnv-init+ :type (unsigned-byte 64)) (bytes 0 :type fixnum) path)

(defun make-out (path)
  (let ((s (open path :direction :output :element-type '(unsigned-byte 8)
                      :if-exists :supersede :if-does-not-exist :create)))
    ;; header placeholder; rewritten at close (the hash covers the data only)
    (write-sequence (make-array +header+ :element-type '(unsigned-byte 8) :initial-element 0) s)
    (%make-out :stream s :path path)))

(defun out-flush (o)
  (let ((p (out-pos o)))
    (when (plusp p)
      (setf (out-h o) (fnv64-buf (out-h o) (out-buf o) 0 p))
      (incf (out-bytes o) p)
      (write-sequence (out-buf o) (out-stream o) :end p)
      (setf (out-pos o) 0))))

(declaim (inline out-room))
(defun out-room (o n)
  (when (> (+ (out-pos o) n) +wbuf+) (out-flush o)))

(defun out-bytes-total (o) (+ (out-bytes o) (out-pos o)))

(defun out-sap (o sap off n)
  "Copy N raw bytes from SAP+OFF (an unchanged record of the old snapshot)."
  (declare (type fixnum off n) (optimize (speed 3) (safety 0)))
  (when (> n +wbuf+)                    ; bigger than the buffer (Arc has 12.9 MB code)
    (loop for k of-type fixnum from 0 below n by +wbuf+
          do (out-sap o sap (+ off k) (min +wbuf+ (- n k))))
    (return-from out-sap))
  (out-room o n)
  (let ((buf (out-buf o)) (p (out-pos o)))
    (declare (type fixnum p))
    (dotimes (i n) (setf (aref buf (+ p i)) (sb-sys:sap-ref-8 sap (+ off i))))
    (setf (out-pos o) (+ p n))))

(defun out-octets (o v)
  (when (> (length v) +wbuf+)           ; bigger than the buffer: in buffer-sized pieces
    (loop for k from 0 below (length v) by +wbuf+
          do (out-octets o (subseq v k (min (length v) (+ k +wbuf+)))))
    (return-from out-octets))
  (out-room o (length v))
  (replace (out-buf o) v :start1 (out-pos o))
  (incf (out-pos o) (length v)))

(defun out-close (o table count recsize stride chain-id block)
  "Flush, write the header, fsync. Returns (bytes fnv-hex)."
  (out-flush o)
  (let ((s (out-stream o))
        (hdr (make-array +header+ :element-type '(unsigned-byte 8) :initial-element 0)))
    (replace hdr (map 'vector #'char-code "EITASNAP"))
    (put-be hdr 8 2 4) (put-be hdr 12 table 4) (put-be hdr 16 count 8) (put-be hdr 24 chain-id 8)
    (put-be hdr 32 block 8) (put-be hdr 40 recsize 4) (put-be hdr 44 stride 4)
    (file-position s 0)
    (write-sequence hdr s)
    (finish-output s)
    (sb-posix:fsync (sb-sys:fd-stream-fd s))
    (close s)
    (list (out-bytes o) (format nil "~(~16,'0X~)" (out-h o)))))

;;; ---------------------------------------------------------------- reader

(defstruct (mapping (:constructor %make-mapping)) sap len (released 0) (advice 0))   ; ADVICE: at rest

;;; A sequential scan of a mapped file leaves every page it passed resident in this
;;; process: clean file pages, which the kernel can reclaim, but which count toward RSS
;;; until unmapped. Major compaction scans the whole base snapshot and resume verification
;;; every file, so a 6.3 GB storage.dat showed as 6.3 GB more RSS (x86-64 Linux: 10.3 GB peak
;;; against 1.2 GB anonymous). Behind a scan, MADV_DONTNEED drops those pages from this
;;; process; the page cache keeps them, so a later touch refaults them without I/O.
;;; Darwin ignores MADV_DONTNEED on a file mapping (the pages stay in RSS); there
;;; msync(MS_INVALIDATE) drops a read-only mapping's clean pages instead (a no-op on Linux).
;;; Advice only: what is read never depends on it (a released page refaults the same bytes).
;;; A snapshot file is read in hashed key order: a point lookup touches one record of
;;; 96-128 bytes on a page nothing else nearby will want. At rest its mappings are
;;; MADV_RANDOM, so a fault reads that page and not the kernel's read-ahead window (about
;;; 128 KB on Linux): without it the window's pages fill the page cache and push out the
;;; pages lookups do reuse. A scan switches the mapping to MADV_SEQUENTIAL and, when it is
;;; done (`release-all`), back to the mapping's advice at rest.
(defconstant +release-step+ (* 64 1024 1024))
(defconstant +madv-random+ 1)           ; Linux and Darwin alike
(defconstant +madv-sequential+ 2)       ; Linux and Darwin alike
(defconstant +madv-dontneed+ 4)         ; Linux and Darwin alike
(defconstant +ms-invalidate+ 2)         ; Darwin

(defun page-range (len start end)
  "The pages of a mapping of LEN bytes that [START, END) names: (values start end). START
   is aligned down; END down, except that an END at or past LEN covers the last (partial)
   page and STOPS THERE: a page past it belongs to another mapping, and MADV_DONTNEED
   zeroes anonymous memory (for a page-aligned file, `len + page` aligned down is one page
   past it, and that page can be the Lisp heap)."
  (let ((mask (1- (sb-posix:getpagesize))))   ; run time: 4 KB on Linux, 16 KB on Apple Silicon
    (values (logandc2 (max 0 start) mask)
            (if (>= end len) (logandc2 (+ len mask) mask) (logandc2 end mask)))))

(defun advise (m start end advice)
  "madvise ADVICE over the pages of M in [START, END) (`page-range`), or with ADVICE
   :RELEASE drop those pages from this process."
  (multiple-value-bind (start end) (page-range (mapping-len m) start end)
    (when (> end start)
      (if (and (eq advice :release) (member :darwin *features*))
          (sb-alien:alien-funcall
           (sb-alien:extern-alien "msync" (function sb-alien:int sb-sys:system-area-pointer
                                                    sb-alien:unsigned-long sb-alien:int))
           (sb-sys:sap+ (mapping-sap m) start) (- end start) +ms-invalidate+)
          (sb-alien:alien-funcall
           (sb-alien:extern-alien "madvise" (function sb-alien:int sb-sys:system-area-pointer
                                                      sb-alien:unsigned-long sb-alien:int))
           (sb-sys:sap+ (mapping-sap m) start) (- end start)
           (if (eq advice :release) +madv-dontneed+ advice))))))

(defun release-range (m start end) (advise m start end :release))

(defun advise-sequential (m)
  "M is about to be read once, front to back: read ahead further, and (Linux) let its pages
   be the first reclaimed."
  (when m (advise m 0 (mapping-len m) +madv-sequential+)))

(defun release-behind (m off)
  "A scan of M has passed byte OFF: release what lies behind it, in steps of 64 MB."
  (when (and m (>= (- off (mapping-released m)) +release-step+))
    (release-range m (mapping-released m) off)
    (setf (mapping-released m) (logandc2 off (1- (sb-posix:getpagesize))))))

(defun advise-random (m)
  "M is read by point lookups: from now on, at rest, a fault reads only its own page."
  (when m (setf (mapping-advice m) +madv-random+) (advise m 0 (mapping-len m) +madv-random+)))

(defun release-all (m)
  "A scan of M is done: release all of it, restart the watermark for the next one, and
   put M back to its advice at rest."
  (when m
    (release-range m 0 (mapping-len m))
    (advise m 0 (mapping-len m) (mapping-advice m))
    (setf (mapping-released m) 0)))

(defun map-file (path)
  "Map PATH read-only. The descriptor is closed once mapped (the mapping stays valid): an
   open snap costs no descriptors, so a stack of many layers cannot exhaust the open-file
   limit (the root checker's 2048 buckets left room for about 20 layers' six files each)."
  (let* ((fd (sb-posix:open (namestring path) sb-posix:o-rdonly))
         (len (handler-case (sb-posix:stat-size (sb-posix:fstat fd))
                (error (e) (sb-posix:close fd) (error e))))
         (sap (unwind-protect (sb-posix:mmap nil len sb-posix:prot-read sb-posix:map-shared fd 0)
                (sb-posix:close fd))))
    (%make-mapping :sap sap :len len)))

(defun unmap (m)
  (when m
    (ignore-errors (sb-posix:munmap (mapping-sap m) (mapping-len m)))))

(defstruct (filter (:constructor %make-filter (map lines slots)))
  map (lines 0 :type fixnum) (slots nil))                ; a layer's filter (`build-filter`)

(defstruct (snap (:constructor %make-snap))
  dir block manifest
  acct slot-map code-map code-idx
  (acct-fence nil) (slot-fence nil)     ; the indexes of accounts.dat, storage.dat (their .fnc files)
  (n-accounts 0 :type fixnum) (n-slots 0 :type fixnum) (n-codes 0 :type fixnum)
  (filter nil))                         ; a layer's filter over its keys (built at open)

(defun read-manifest (dir)
  (with-open-file (in (merge-pathnames "MANIFEST.sexp" (as-dir dir)) :if-does-not-exist nil)
    (and in (let ((*read-eval* nil)) (read in nil nil)))))

(defun snap-sealed-p (dir)
  "Complete: the manifest exists (it is written last, inside a directory renamed into
   place only after every file was fsynced) and every file has the size it records.
   Cheap; `snap-verify` checks the bytes."
  (let ((m (ignore-errors (read-manifest dir))))
    (and (listp m) (getf m :files)
         (every (lambda (f)
                  (destructuring-bind (name bytes fnv) f
                    (declare (ignore fnv))
                    (let ((p (probe-file (merge-pathnames name (as-dir dir)))))
                      (and p (= (+ +header+ bytes)
                                (with-open-file (s p :element-type '(unsigned-byte 8)) (file-length s)))))))
                (getf m :files))
         m)))

(defun snap-content-hash (manifest)
  "The snapshot's content hash: FNV-1a 64 over its files' names, sizes and hashes."
  (let ((h +fnv-init+))
    (dolist (f (getf manifest :files))
      (let ((s (map '(simple-array (unsigned-byte 8) (*)) #'char-code
                    (format nil "~A ~D ~A;" (first f) (second f) (third f)))))
        (setf h (fnv64-buf h s 0 (length s)))))
    (format nil "~(~16,'0X~)" h)))

(defun snap-open (dir &key slots)
  "Map the snapshot at DIR and read its fences (accounts.fnc, storage.fnc: its writer built
   them); a layer gets its filter, over its slots too with SLOTS (the replay's reader: one
   scan of its storage.dat). A snapshot of format version 1 (raw key order) is refused."
  (let* ((dir (as-dir dir)) (m (snap-sealed-p dir)))
    (unless m (error "snapshot ~A is not complete (no manifest, or a file of the wrong size)" dir))
    (unless (eql (getf m :version) 2)
      (error "snapshot ~A is format version ~A: only version 2 (hashed keys) is read" dir (getf m :version)))
    (flet ((mf (name) (map-file (merge-pathnames name dir))))
      (let* ((c (getf m :counts))
             (s (%make-snap :dir dir :block (getf m :block) :manifest m
                            :acct (mf "accounts.dat") :slot-map (mf "storage.dat")
                            :code-map (mf "code.dat") :code-idx (mf "code.idx")
                            :acct-fence (read-fence-file (merge-pathnames "accounts.fnc" dir))
                            :slot-fence (read-fence-file (merge-pathnames "storage.fnc" dir))
                            :n-accounts (getf c :accounts) :n-slots (getf c :slots) :n-codes (getf c :codes))))
        (when (snap-layer-p s)
          (setf (snap-filter s) (build-filter s slots)))
        (mapc #'advise-random (list (snap-acct s) (snap-slot-map s) (snap-code-map s) (snap-code-idx s)))
        s))))

(defun snap-kind-p (m kind)
  "Is the manifest M of KIND (:base or :layer)? A manifest without :kind is a base."
  (eq (or (getf m :kind) :base) kind))
(defun snap-layer-p (s) (snap-kind-p (snap-manifest s) :layer))
(defun snap-parent (s) (getf (snap-manifest s) :parent))

(defun snap-close (s)
  (when s
    (dolist (m (list (snap-acct s) (snap-slot-map s) (snap-code-map s) (snap-code-idx s)
                     (and (snap-filter s) (filter-map (snap-filter s)))))
      (unmap m))))

(defun snap-verify (s)
  "Re-hash every file and compare with the manifest (I3: resume loads only the bytes
   whose root was checked). Returns the content hash, or signals."
  (let ((m (snap-manifest s)))
    (dolist (f (getf m :files))
      (destructuring-bind (name bytes fnv) f
        (let* ((mp (map-file (merge-pathnames name (snap-dir s))))
               (h (unwind-protect
                       (let ((h +fnv-init+) (end (+ +header+ bytes)))
                         (loop for start from +header+ below end by +release-step+
                               for stop = (min end (+ start +release-step+))
                               do (setf h (fnv64-sap h (mapping-sap mp) start stop))
                                  (release-behind mp stop))
                         h)
                    (unmap mp))))
          (unless (string-equal fnv (format nil "~(~16,'0X~)" h))
            (error "snapshot ~A: ~A has FNV ~(~16,'0X~), manifest says ~A" (snap-dir s) name h fnv)))))
    (snap-content-hash m)))

(defun snap-files (dir)
  "The snapshot at DIR as its manifest alone, nothing mapped: what `snap-verify` and
   `snap-evict` need of one this process may not have open."
  (%make-snap :dir (as-dir dir) :manifest (read-manifest dir)))

(defun snap-evict (s)
  "Drop the pages of S's files from this process's mappings and (Linux) from the page cache
   (POSIX_FADV_DONTNEED drops a clean page no process maps), so that the next read comes from
   the disk: a bit flipped in a cached page of a file whose disk bytes are right goes with the
   page. Advice only, nothing is promised: `snap-verify` afterwards says what the bytes are.
   Elsewhere (Darwin has no such call) only the mappings are released."
  (dolist (m (list (snap-acct s) (snap-slot-map s) (snap-code-map s) (snap-code-idx s)))
    (when m (release-range m 0 (mapping-len m))))
  #+linux
  (dolist (f (getf (snap-manifest s) :files))
    (let ((fd (sb-posix:open (namestring (merge-pathnames (first f) (snap-dir s))) sb-posix:o-rdonly)))
      (unwind-protect
           (sb-alien:alien-funcall
            (sb-alien:extern-alien "posix_fadvise" (function sb-alien:int sb-alien:int sb-alien:long
                                                             sb-alien:long sb-alien:int))
            fd 0 0 4)                   ; the whole file, POSIX_FADV_DONTNEED
        (sb-posix:close fd)))))

;;; key comparison: KEY is an octet vector; the record key is at SAP+OFF
(declaim (inline cmp-key))
(defun cmp-key (key sap off n)
  "-1 / 0 / 1: KEY[0,N) against the N bytes at SAP+OFF."
  (declare (type (simple-array (unsigned-byte 8) (*)) key) (type fixnum off n)
           (optimize (speed 3) (safety 0)))
  (dotimes (i n 0)
    (let ((a (aref key i)) (b (sb-sys:sap-ref-8 sap (+ off i))))
      (cond ((< a b) (return -1)) ((> a b) (return 1))))))

(defun cmp-sap* (sap1 off1 sap2 off2 n)
  "-1 / 0 / 1 comparing N bytes at SAP1+OFF1 with those at SAP2+OFF2."
  (declare (type fixnum off1 off2 n) (optimize (speed 3) (safety 0)))
  (dotimes (i n 0)
    (let ((a (sb-sys:sap-ref-8 sap1 (+ off1 i))) (b (sb-sys:sap-ref-8 sap2 (+ off2 i))))
      (cond ((< a b) (return -1)) ((> a b) (return 1))))))

;;; ---------------------------------------------------------------- the fence
;;;
;;; A point lookup narrows the sorted records to a few dozen through an in-memory radix
;;; index, the FENCE, then binary-searches them. A fence node covers records whose keys
;;; share their first BIT bits and splits them by the next R bits: A[p] is the first
;;; record whose R bits there are >= p, so bucket p is [A[p], A[p+1]). A bucket of more
;;; than +fence-split+ records gets a node of its own, keyed by the bits after its
;;; records' common prefix: in storage.dat a big contract's slots (one address) are split
;;; by the slot's bits. 4 bytes per 64..128 records (+fence-bucket+), 8 in a node whose
;;; records reach 2^32 (*FENCE-U32-LIMIT*). The writer builds its top level as it emits
;;; records and its kids from the records it just wrote, and persists it
;;; (`write-fence-file`), so opening reads it (`read-fence-file`).

(defconstant +fence-bucket+ 128 "The most records per bucket the fence aims at.")
(defconstant +fence-split+ 512 "A bucket over this many records gets a node of its own.")
(defvar *fence-u32-limit* (ash 1 32)
  "A node's entries (record numbers up to its end) are u32 when its end is below this, else
   u64. A variable so that the tests cross it with few records.")

(deftype fence-vec () '(or (simple-array (unsigned-byte 32) (*)) (simple-array (unsigned-byte 64) (*))))
(defun make-fence-vec (n wide) (make-array n :element-type (if wide '(unsigned-byte 64) '(unsigned-byte 32))))
(defun fence-wide-p (a) (typep a '(simple-array (unsigned-byte 64) (*))))

(defstruct (fence (:constructor %make-fence (a bit r)))
  (a (make-fence-vec 0 nil) :type fence-vec)
  (bit 0 :type fixnum) (r 0 :type fixnum)
  (kids nil))                           ; NIL, or bucket -> fence (a hash table)

(declaim (inline sap-bits))
(defun sap-bits (sap off bit r klen)
  "R bits (R <= 30) of the KLEN-byte key at SAP+OFF from bit BIT on (0 past its end)."
  (declare (type fixnum off bit r klen) (optimize (speed 3) (safety 0)))
  (let ((x 0) (b0 (ash bit -3)))
    (declare (type (unsigned-byte 40) x) (type fixnum b0))
    (dotimes (i 5) (let ((j (+ b0 i))) (setf x (logior (ash x 8) (if (< j klen) (sb-sys:sap-ref-8 sap (+ off j)) 0)))))
    (ldb (byte r (- 40 (logand bit 7) r)) x)))

(defun fence-radix (n)
  "The radix bits of a node over N records: buckets of 64..128."
  (min 30 (max 1 (integer-length (floor n +fence-bucket+)))))

(defun fence-node (sap recsize klen lo hi bit &optional release)
  "The node over records [LO, HI) of the file mapped at SAP (keys of KLEN bytes, equal
   in their first BIT bits). RELEASE: that mapping, whose pages the pass releases behind
   it, every +RELEASE-STEP+ bytes (a node's kids re-read their records and release them)."
  (declare (type fixnum recsize klen lo hi bit) (optimize (speed 3) (safety 0)))
  (let* ((r (fence-radix (- hi lo)))
         (a (make-fence-vec (1+ (ash 1 r)) (>= hi *fence-u32-limit*)))
         (f (%make-fence a bit r)) (p 0)
         (step (max 1 (floor +release-step+ recsize))) (done lo))
    (declare (type fixnum r p step done))
    (loop for j of-type fixnum from lo below hi
          do (let ((b (sap-bits sap (+ +header+ (* j recsize)) bit r klen)))
               (declare (type fixnum b))
               (loop while (<= p b) do (setf (aref a p) j) (incf p))
               (when (and release (>= (- j done) step))
                 (release-range release (+ +header+ (* done recsize)) (+ +header+ (* j recsize)))
                 (setf done j))))
    (when release (release-range release (+ +header+ (* done recsize)) (+ +header+ (* hi recsize))))
    (loop while (<= p (ash 1 r)) do (setf (aref a p) hi) (incf p))
    (fence-split! f sap recsize klen release)))

(defun fence-split! (f sap recsize klen &optional release)
  "Give every bucket of F over +FENCE-SPLIT+ records a node of its own, keyed by the bits
   after its records' common prefix (the records are those of the file mapped at SAP).
   Returns F."
  (declare (type fixnum recsize klen) (optimize (speed 3) (safety 0)))
  (let ((a (fence-a f)))
    (dotimes (p (ash 1 (fence-r f)) f)
      (let ((blo (aref a p)) (bhi (aref a (1+ p))))
        (when (> (- bhi blo) +fence-split+)
          ;; the first bit where the bucket's first and last keys differ
          (let* ((o1 (+ +header+ (* blo recsize))) (o2 (+ +header+ (* (1- bhi) recsize)))
                 (cb (dotimes (i klen nil)
                       (let ((x (sb-sys:sap-ref-8 sap (+ o1 i))) (y (sb-sys:sap-ref-8 sap (+ o2 i))))
                         (unless (= x y) (return (+ (* 8 i) (- 8 (integer-length (logxor x y))))))))))
            (when cb
              (setf (gethash p (or (fence-kids f) (setf (fence-kids f) (make-hash-table))))
                    (fence-node sap recsize klen blo bhi cb release)))))))))

(defun build-fence (m recsize klen count &optional release)
  "The fence of the COUNT records of the mapping M (NIL when there are none). RELEASE:
   drop M's pages behind the pass."
  (and (plusp count)
       (progn (when release (advise-sequential m))
              (fence-node (mapping-sap m) recsize klen 0 count 0 (and release m)))))

(defun lower-bound (m f count recsize key klen)
  "Index of the first of the COUNT records of the mapping M whose KLEN-byte key is >= KEY
   (COUNT when none), through its fence F (NIL: over the whole file)."
  (declare (type fixnum count recsize klen) (type (simple-array (unsigned-byte 8) (*)) key)
           (optimize (speed 3) (safety 0)))
  (let ((sap (mapping-sap m)) (lo 0) (hi count))
    (declare (type fixnum lo hi))
    (sb-sys:with-pinned-objects (key)
      (let ((ksap (sb-sys:vector-sap key)))
        (loop while f
              do (let ((p (sap-bits ksap 0 (fence-bit f) (fence-r f) klen)) (a (fence-a f)))
                   (declare (type fixnum p))
                   (setf lo (aref a p) hi (aref a (1+ p)))
                   (let ((kid (and (> (- hi lo) +fence-split+) (fence-kids f) (gethash p (fence-kids f)))))
                     (setf f nil)
                     (when kid
                       ;; the kid's records share their first BIT bits: a KEY that does not
                       ;; is below or above all of them
                       (let* ((bit (fence-bit kid)) (nb (ash bit -3)) (off (+ +header+ (* lo recsize)))
                              (c (cmp-sap* ksap 0 sap off nb)))
                         (declare (type fixnum bit nb off c))
                         (when (and (zerop c) (logtest bit 7))
                           (let ((x (ash (sb-sys:sap-ref-8 ksap nb) (- (logand bit 7) 8)))
                                 (y (ash (sb-sys:sap-ref-8 sap (+ off nb)) (- (logand bit 7) 8))))
                             (setf c (cond ((< x y) -1) ((> x y) 1) (t 0)))))
                         (cond ((minusp c) (setf hi lo))
                               ((plusp c) (setf lo hi))
                               (t (setf f kid))))))))))
    ;; the lower bound is in [lo, hi]
    (loop while (< lo hi)
          do (let ((mid (ash (+ lo hi) -1)))
               (declare (type fixnum mid))
               (if (plusp (cmp-key key sap (+ +header+ (* mid recsize)) klen))
                   (setf lo (1+ mid))
                   (setf hi mid))))
    lo))

(defun find-record (m f count recsize key klen)
  "Index of the record of the mapping M (fence F) whose KLEN-byte key equals KEY, or NIL."
  (let ((i (lower-bound m f count recsize key klen)))
    (declare (type fixnum i))
    (and (< i count) (zerop (cmp-key key (mapping-sap m) (+ +header+ (* i recsize)) klen)) i)))

(defun verify-fences (s &optional (n 4096))
  "Look up N records of each of S's tables (evenly spread, the first and the last among
   them) by their keys through the fence, as every read does (`lower-bound`), and signal
   unless each is found at its own index. The root pass reads the base's records in order,
   so this is what checks the fences it is about to vouch for."
  (dolist (table '(:accounts :storage) s)
    (multiple-value-bind (m f count recsize klen) (table-of s table)
      (let ((k (min n count)) (key (make-array klen :element-type '(unsigned-byte 8))))
        (dotimes (j k)
          (let ((i (if (= k 1) 0 (floor (* j (1- count)) (1- k)))))
            (dotimes (b klen) (setf (aref key b) (sb-sys:sap-ref-8 (mapping-sap m) (+ +header+ (* i recsize) b))))
            (let ((got (lower-bound m f count recsize key klen)))
              (unless (= got i)
                (error "~A: the ~(~A~) fence finds record ~D at ~D (a corrupt fence)" (snap-dir s) table i got)))))))))

(defun snap-code (s codehash)
  "The code (a fresh octet vector) whose keccak is CODEHASH, or NIL."
  (when (= codehash +empty-code-hash+) (return-from snap-code (make-array 0 :element-type '(unsigned-byte 8))))
  (let ((i (find-record (snap-code-idx s) nil (snap-n-codes s) 40 (int->octets codehash 32) 32)))
    (when i
      (let* ((off (sap-be (mapping-sap (snap-code-idx s)) (+ +header+ (* i 40) 32) 8))
             (csap (mapping-sap (snap-code-map s)))
             (len (sap-be csap (+ +header+ off 32) 4))
             (v (make-array len :element-type '(unsigned-byte 8))))
        (dotimes (i len v) (setf (aref v i) (sb-sys:sap-ref-8 csap (+ +header+ off 36 i))))))))

(defun snap-map-codes (s fn)
  "FN (codehash offset length sap) for every code blob, in codehash order; the bytes are
   at SAP+OFFSET (no copy)."
  (let ((isap (mapping-sap (snap-code-idx s))) (csap (mapping-sap (snap-code-map s))))
    (advise-sequential (snap-code-idx s)) (advise-sequential (snap-code-map s))
    (dotimes (i (snap-n-codes s))
      (let* ((off (sap-be isap (+ +header+ (* i 40) 32) 8))
             (len (sap-be csap (+ +header+ off 32) 4)))
        (funcall fn (sap-be isap (+ +header+ (* i 40)) 32) (+ +header+ off 36) len csap)))
    (release-all (snap-code-idx s))
    (release-all (snap-code-map s))))

;;; ---------------------------------------------------------------- layers: lookup
;;;
;;; A stack is LAYERS (newest first) over BASE (a base snap, or NIL for the empty state).
;;; A layer is a layer snap, or a FOREIGN layer: the replay's frozen RAM layers, answered
;;; through *FOREIGN-LAYER* (snapshot-world.lisp); the foreign layers are the newest, above
;;; every snap. Lean: `lookupAcct`, `lookupSlot`, `mat` (Evm.Persist.Layered).

(defvar *foreign-layer* nil
  "NIL, or a function (op layer &rest args) answering for a layer that is not a snap:
   (:account l addr) -> (values present nonce balance codehash mark code), CODE the
                        code octets when the layer holds them (else NIL: by CODEHASH)
   (:slot l addr slot) -> (values present value wiped)
   (:map-slots l addr fn) -> wiped (FN (slot value) for every slot it holds)
   (:code l hash) -> octets or NIL")

;;; The layer filter: a blocked Bloom filter per layer snap, built at open (never on disk),
;;; over three kinds of key: the layer's accounts (keccak(addr)), the accounts it WIPED, and,
;;; opened for the replay's reads (`snap-open` :slots), its slots (keccak(addr) ‖
;;; keccak(slot)). The +FILTER-K+ bits of a key lie in one 512-bit line: a lookup for a key the
;;; layer does not hold costs one cache line. No false negatives, so a read that skips the
;;; layers the filter rules out is the full walk's (Lean `applyAll_filter_slot_superset`); a false
;;; positive costs a probe. The bits are outside the heap (an anonymous mapping, unmapped by
;;; `snap-close`): *FILTER-BITS-PER-KEY* / 8 bytes per key.
(defparameter *filter-bits-per-key* 12)
(defconstant +filter-k+ 6)
(defconstant +tag-account+ 0)
(defconstant +tag-wiped+ 1)
(defconstant +tag-slot+ 2)

(declaim (inline mix64))
(defun mix64 (x)
  "A 64-bit finalizer (murmur3's): every input bit reaches every output bit."
  (declare (type (unsigned-byte 64) x) (optimize (speed 3) (safety 0)))
  (let* ((x (logxor x (ash x -33)))
         (x (ldb (byte 64 0) (* x #xFF51AFD7ED558CCD)))
         (x (logxor x (ash x -33)))
         (x (ldb (byte 64 0) (* x #xC4CEB9FE1A85EC53))))
    (logxor x (ash x -33))))

(declaim (inline filter-hash))
(defun filter-hash (tag a b)
  "(values h g): the hashes of a key of kind TAG whose hashed parts start with the 64-bit
   words A (the account) and B (the slot, or 0). H picks the line, G the bits in it."
  (declare (type (unsigned-byte 64) a b) (type (integer 0 2) tag))
  (let ((h (mix64 (logxor b (mix64 (ldb (byte 64 0) (+ a (* tag #x9E3779B97F4A7C15))))))))
    (values h (mix64 h))))

(defun filter-probe (f h g set)
  "SET: set the bits of the key hashed (H G) in F; else whether they are all set."
  (declare (type (unsigned-byte 64) h g) (optimize (speed 3) (safety 0)))
  (let ((sap (mapping-sap (filter-map f)))
        (line (ash (* (ldb (byte 32 32) h) (the fixnum (filter-lines f))) -32)))
    (declare (type fixnum line))
    (dotimes (i +filter-k+ t)
      (let* ((p (ldb (byte 9 (* 9 i)) g)) (o (+ (* 64 line) (ash p -3))) (m (ash 1 (logand p 7)))
             (byte (sb-sys:sap-ref-8 sap o)))
        (declare (type fixnum p o m byte))
        (if set
            (setf (sb-sys:sap-ref-8 sap o) (logior byte m))
            (when (zerop (logand byte m)) (return nil)))))))

(defun word64 (v)
  "The first 64-bit word of the octet vector V, as `sap-ref-64` reads a record's."
  (sb-sys:with-pinned-objects (v) (sb-sys:sap-ref-64 (sb-sys:vector-sap v) 0)))

(defun key-hash (tag hkey &optional hslot)
  "`filter-hash` of the key HKEY (an account, TAG +TAG-ACCOUNT+ or +TAG-WIPED+) or HKEY,
   HSLOT (a slot, +TAG-SLOT+), 32 octets each."
  (filter-hash tag (word64 hkey) (if hslot (word64 hslot) 0)))

(defun scan-records (m count recsize fn)
  "FN (sap off) for each of the COUNT records of the mapping M, front to back, its pages
   released behind the scan."
  (when (plusp count)
    (advise-sequential m)
    (let ((sap (mapping-sap m)))
      (dotimes (i count)
        (let ((off (+ +header+ (* i recsize))))
          (funcall fn sap off)
          (release-behind m off))))
    (release-all m)))

(defun build-filter (s slots)
  "The filter of the layer S: its accounts and WIPED accounts, with SLOTS its slots too."
  (let* ((keys (+ (snap-n-accounts s) (if slots (snap-n-slots s) 0)))
         (lines (max 1 (ceiling (* *filter-bits-per-key* keys) 512)))
         (len (* 64 lines))
         (f (%make-filter (%make-mapping :sap (sb-posix:mmap nil len (logior sb-posix:prot-read sb-posix:prot-write)
                                                             (logior sb-posix:map-private sb-posix:map-anon) -1 0)
                                         :len len)
                          lines slots)))
    (flet ((add (tag a b) (multiple-value-bind (h g) (filter-hash tag a b) (filter-probe f h g t))))
      (scan-records (snap-acct s) (snap-n-accounts s) +acct-rec-2+
                    (lambda (sap off)
                      (let ((a (sb-sys:sap-ref-64 sap off)))
                        (add +tag-account+ a 0)
                        (when (logtest +flag-wiped+ (sap-be sap (+ off 52) 4)) (add +tag-wiped+ a 0)))))
      (when slots
        (scan-records (snap-slot-map s) (snap-n-slots s) +slot-rec-2+
                      (lambda (sap off) (add +tag-slot+ (sb-sys:sap-ref-64 sap off) (sb-sys:sap-ref-64 sap (+ off 32)))))))
    f))

(defun maybe-p (s h g &optional slot)
  "S may hold the key hashed (H G): a base, or a layer whose filter does not rule it out.
   SLOT: a slot's key; a filter without slots does not rule it out."
  (let ((f (snap-filter s)))
    (or (null f) (and slot (not (filter-slots f))) (filter-probe f h g nil))))

(defun maybe-holds-p (s hkey &optional (tag +tag-account+) hslot)
  "S may hold the key HKEY of kind TAG (HSLOT with +TAG-SLOT+)."
  (multiple-value-bind (h g) (key-hash tag hkey hslot) (maybe-p s h g hslot)))

;;; The stack's disk layers and base are keyed by hashed key; its RAM layers by address and
;;; slot, as the world is. So the walk below asks the RAM layers by address and hands the
;;; rest of the stack, from its first snap, to the hashed reader (`lookup-account-h`,
;;; `view-slot-h`, `view-map-storage-h`). HKEY and HSLOT, keccak(ADDR) and keccak(SLOT) as 32
;;; octets, are the caller's (this file computes no hashes): octets, or a function returning
;;; them, called only when the walk reaches a snap.

(defun force-key (k) (if (functionp k) (funcall k) k))

(defun foreign-op (op l &rest args) (apply *foreign-layer* op l args))

(defun lookup-account (layers base addr &optional hkey)
  "Lean `lookupAcct`: (values present nonce balance codehash mark code) from the newest
   layer that mentions ADDR, else from BASE (whose mark is its exists-empty flag)."
  (let ((disk (member-if #'snap-p layers)))
    (dolist (l (ldiff layers disk))
      (multiple-value-bind (present nonce balance codehash mark code) (foreign-op :account l addr)
        (when present (return-from lookup-account (values t nonce balance codehash mark code)))))
    (if (or disk base)
        (multiple-value-bind (present nonce balance codehash mark) (lookup-account-h disk base (force-key hkey))
          (values present nonce balance codehash mark nil))
        (values nil 0 0 +empty-code-hash+ nil))))

(defun s1-included-p (nonce balance codehash has-storage mark)
  "The inclusion rule S1 (Lean `mat`): an account is in the state iff it is non-empty, has
   storage, or carries the existence mark. Its stored flag is then `empty`."
  (or (plusp nonce) (plusp balance) (/= codehash +empty-code-hash+) has-storage mark))

(defun view-account (layers base addr &optional hkey hslot-of)
  "Lean `view` at ADDR (the merged state, materialized): (values found nonce balance
   codehash exists-empty code) (CODE: see `lookup-account`). An address no layer mentions
   and BASE lacks has no storage either (every layer carries the fields of the addresses
   whose storage it touches, and BASE is materialized), so it is absent. HKEY, HSLOT-OF:
   see `view-has-storage-p`."
  (multiple-value-bind (present nonce balance codehash mark code) (lookup-account layers base addr hkey)
    (let ((empty (and (zerop nonce) (zerop balance) (= codehash +empty-code-hash+))))
      (cond ((not present) (values nil 0 0 +empty-code-hash+ nil))
            ((not empty) (values t nonce balance codehash nil code))
            ((or mark (view-has-storage-p layers base addr hkey hslot-of)) (values t 0 0 codehash t))
            (t (values nil 0 0 +empty-code-hash+ nil))))))

(defun view-slot (layers base addr slot &optional hkey hslot)
  "Lean `lookupSlot`: the newest layer that sets SLOT decides; one that wiped ADDR's
   storage answers 0; else BASE."
  (let ((disk (member-if #'snap-p layers)))
    (dolist (l (ldiff layers disk))
      (multiple-value-bind (present value wiped) (foreign-op :slot l addr slot)
        (cond (present (return-from view-slot value)) (wiped (return-from view-slot 0)))))
    (if (or disk base) (view-slot-h disk base (force-key hkey) (force-key hslot)) 0)))

(defun view-code (layers base hash)
  "The code whose keccak is HASH from any layer or BASE (codes are content-addressed)."
  (or (dolist (l layers) (let ((c (if (snap-p l) (snap-code l hash) (foreign-op :code l hash)))) (when c (return c))))
      (and base (snap-code base hash))
      (and (= hash +empty-code-hash+) (make-array 0 :element-type '(unsigned-byte 8)))))

(defun view-has-storage-p (layers base addr &optional hkey hslot-of)
  "Does ADDR hold a nonzero slot in the view? The RAM layers' slots (raw) override the
   snaps' (hashed): HSLOT-OF, a function from a slot to keccak(slot) (32 octets), relates
   the two."
  (let ((above (make-hash-table)) (disk (member-if #'snap-p layers)))
    (flet ((note (k v) (unless (nth-value 1 (gethash k above)) (setf (gethash k above) v)))
           (above-p () (loop for v being the hash-values of above thereis (plusp v))))
      (dolist (l (ldiff layers disk))
        (when (foreign-op :map-slots l addr #'note) (return-from view-has-storage-p (above-p))))
      (or (above-p)
          (and (or disk base)
               (let ((hidden (make-hash-table)))
                 (loop for k being the hash-keys of above
                       do (setf (gethash (octets->int (funcall hslot-of k)) hidden) t))
                 (view-map-storage-h disk base (force-key hkey)
                                     (lambda (hs v) (declare (ignore v))
                                       (unless (gethash (octets->int hs) hidden) (return-from view-has-storage-p t))))
                 nil))))))

;;; ---------------------------------------------------------------- layers: composing
;;;
;;; Lean `composeAll` / `apply` over key ranges, on raw records (no slot is decoded): minor
;;; compaction (layers -> one layer), major compaction (base + layers -> a base) and the
;;; layered root check all go through `compose-range`.

(defun zero-bytes-p (sap off n)
  (declare (type fixnum off n) (optimize (speed 3) (safety 0)))
  (dotimes (i n t) (unless (zerop (sb-sys:sap-ref-8 sap (+ off i))) (return nil))))

;;; compose-range: the one merge. A RUN is the records [I, J) of a mapped file, RECSIZE
;;; bytes each, ascending by the KLEN-byte key at their start; STOP: the run's source wiped
;;; the account whose slots the run holds, so the sources after it are not read. Lean:
;;; `composeRuns` over (run, stop) pairs.

(defstruct (run (:constructor make-run (sap i j recsize klen &optional stop)))
  (sap (sb-sys:int-sap 0) :type sb-sys:system-area-pointer)
  (i 0 :type fixnum) (j 0 :type fixnum) (recsize 0 :type fixnum) (klen 0 :type fixnum)
  (stop nil))

(defun compose-range (runs fn &key drop-zero)
  "Lean `composeRuns` (Evm.Persist.Layered, Part E): the k-way merge of RUNS, newest
   first, up to and including the first with STOP set. On equal keys the newest run's
   record wins and every run moves past the key. FN (sap off) for each winning record, in
   key order. DROP-ZERO: the offset of a 32-byte value in the records; a winner whose value
   is 0 (a tombstone) is not passed on (Lean `viewRange_slot`'s filter: the base is among
   the sources). Returns the number of records passed to FN."
  (let* ((runs (coerce (let ((k (position-if #'run-stop runs))) (if k (subseq runs 0 (1+ k)) runs))
                       'simple-vector))
         (k (length runs)) (n 0))
    (declare (type fixnum k n))
    (loop
      (let ((best nil) (boff 0))
        (declare (type fixnum boff))
        (dotimes (q k)
          (let ((r (svref runs q)))
            (when (< (run-i r) (run-j r))
              (let ((off (+ +header+ (* (run-i r) (run-recsize r)))))
                (when (or (null best) (minusp (cmp-sap* (run-sap r) off (run-sap best) boff (run-klen r))))
                  (setf best r boff off))))))
        (unless best (return n))
        (let ((bsap (run-sap best)) (klen (run-klen best)))
          (unless (and drop-zero (zero-bytes-p bsap (+ boff drop-zero) 32))
            (funcall fn bsap boff)
            (incf n))
          (dotimes (q k)              ; every run at this key moves on (the newest won)
            (let ((r (svref runs q)))
              (when (and (< (run-i r) (run-j r))
                         (zerop (cmp-sap* (run-sap r) (+ +header+ (* (run-i r) (run-recsize r))) bsap boff klen)))
                (incf (run-i r))))))))))

(defun key-range (p bits klen)
  "(values lo hi): the KLEN-byte keys whose first BITS bits are the integer P, as the
   range [LO, HI) of octet vectors (HI NIL: P is the last prefix, the range is unbounded)."
  (let ((shift (- (* 8 klen) bits)))
    (values (int->octets (ash p shift) klen)
            (and (< (1+ p) (ash 1 bits)) (int->octets (ash (1+ p) shift) klen)))))

(defun table-of (s table)
  "(values mapping fence count recsize klen) of S's TABLE, :accounts or :storage."
  (ecase table
    (:accounts (values (snap-acct s) (snap-acct-fence s) (snap-n-accounts s) +acct-rec-2+ 32))
    (:storage (values (snap-slot-map s) (snap-slot-fence s) (snap-n-slots s) +slot-rec-2+ 64))))

(defun snap-run (s table lo hi &optional stop)
  "The run of S's TABLE (:accounts or :storage) over the keys [LO, HI) (octet vectors of
   the table's key length; NIL: unbounded; HI :KEY: the one key LO), found through its
   fence."
  (multiple-value-bind (m f count recsize klen) (table-of s table)
    (let ((i (if lo (lower-bound m f count recsize lo klen) 0)))
      (make-run (mapping-sap m) i
                (cond ((eq hi :key)
                       (if (and (< i count) (zerop (cmp-key lo (mapping-sap m) (+ +header+ (* i recsize)) klen))) (1+ i) i))
                      (hi (lower-bound m f count recsize hi klen))
                      (t count))
                recsize klen stop))))

;;; ---------------------------------------------------------------- compositions
;;;
;;; A resume point is a COMPOSITION: a base and the layers above it, oldest first, each
;;; with its content hash — (:base B hash) (:layer P N hash) ... An anchor line records
;;; it (as its hash field) so a resume loads exactly the bytes the root check read:
;;;   "s4900000.4659a9fe4981dc3e+l4900000-4902000.2b53b206b9fa6058"
;;; A bare hash (every anchor before layers) is the base snap at the anchor's block.
;;; Lean: `Comp`, `Point` (Evm.Persist.Layered, Part D).

(defun composition-string (comps)
  (if (and (= (length comps) 1) (eq (first (first comps)) :base))
      (third (first comps))             ; a lone base keeps the bare form: its hash
      (format nil "~{~A~^+~}"
              (mapcar (lambda (c)
                        (ecase (first c)
                          (:base (format nil "s~D.~A" (second c) (third c)))
                          (:layer (format nil "l~D-~D.~A" (second c) (third c) (fourth c)))))
                      comps))))

(defun parse-composition (string block)
  "The components of STRING (an anchor's hash field) for an anchor at BLOCK; NIL STRING
   (an anchor from before content hashes): the base at BLOCK, hash unknown."
  (flet ((num (str a b) (parse-integer str :start a :end b)))
    (cond ((null string) (list (list :base block nil)))
          ((not (find #\. string)) (list (list :base block string)))
          (t (loop for part in (split-string string #\+)
                   for dot = (position #\. part)
                   collect (ecase (char part 0)
                             (#\s (list :base (num part 1 dot) (subseq part (1+ dot))))
                             (#\l (let ((dash (position #\- part)))
                                    (list :layer (num part 1 dash) (num part (1+ dash) dot)
                                          (subseq part (1+ dot)))))))))))

(defun split-string (s ch)
  (loop with start = 0
        for p = (position ch s :start start)
        collect (subseq s start p)
        while p do (setf start (1+ p))))

(defun component-path (dir comp)
  (ecase (first comp)
    (:base (snap-path dir (second comp)))
    (:layer (layer-path dir (second comp) (third comp)))))

(defun component-of (s)
  "The component an open snap S is, with its content hash."
  (let ((m (snap-manifest s)))
    (if (snap-layer-p s)
        (list :layer (getf m :parent) (getf m :block) (getf m :content-hash))
        (list :base (getf m :block) (getf m :content-hash)))))

;;; ---------------------------------------------------------------- code tables, manifest, publication

(defun codes-ascending (codes)
  "CODES (an alist of (codehash . octets)) without duplicate hashes, the last occurrence
   kept (as `remove-duplicates` keeps it), in ascending hash order. One hash table pass:
   SBCL 2.5.8's list `remove-duplicates` :test #'= is quadratic, and a minor compaction over
   Base's old layers hands in ~500k codes (minutes per 100k; the 2026-12-21 compaction)."
  (let ((h (make-hash-table :test 'eql :size (max 16 (length codes)))) (l '()))
    (dolist (c codes) (setf (gethash (car c) h) c))
    (maphash (lambda (k c) (declare (ignore k)) (push c l)) h)
    (sort l #'< :key #'car)))

(defun write-codes (dir chain-id block base codes)
  "code.dat and code.idx in DIR: BASE's codes (in hash order; BASE NIL: none) merged with
   CODES: an alist of (codehash . octets) in any order, duplicates ignored (octets may be a
   function of no arguments returning them), or a function of no arguments returning the
   next (codehash . octets) in strictly ascending hash order, NIL at the end (the importer's
   stream). Returns (values file-entries count)."
  (let* ((next (if (functionp codes)
                   (let ((last -1))
                     (lambda () (let ((c (funcall codes)))
                                  (when c
                                    (unless (> (car c) last) (error "write-codes: code ~X out of order" (car c)))
                                    (setf last (car c)))
                                  c)))
                   (let ((l (codes-ascending codes)))
                     (lambda () (pop l)))))
         (head (funcall next))
         (o (make-out (merge-pathnames "code.dat" dir)))
         (oi (make-out (merge-pathnames "code.idx" dir)))
         (n 0) (hdr (make-array 36 :element-type '(unsigned-byte 8))))
    (flet ((note (hash)
             (out-int oi hash 32) (out-int oi (out-bytes-total o) 8)
             (incf n))
           (pad ()
             (let ((r (mod (out-bytes-total o) 8)))
               (unless (zerop r) (out-octets o (make-array (- 8 r) :element-type '(unsigned-byte 8) :initial-element 0))))))
      (flet ((put-new (hash bytes)
               (when (functionp bytes) (setf bytes (funcall bytes)))   ; supplied lazily
               (note hash)
               (put-be hdr 0 hash 32) (put-be hdr 32 (length bytes) 4)
               (out-octets o hdr) (out-octets o (coerce bytes '(simple-array (unsigned-byte 8) (*)))) (pad)))
        (when base
          (snap-map-codes base
                          (lambda (hash off len sap)
                            (loop while (and head (< (car head) hash))
                                  do (put-new (car head) (cdr head)) (setf head (funcall next)))
                            (when (and head (= (car head) hash)) (setf head (funcall next)))
                            (note hash)
                            (out-sap o sap (- off 36) (+ 36 len)) (pad))))
        (loop while head do (put-new (car head) (cdr head)) (setf head (funcall next)))))
    (values (list (list* "code.dat" (out-close o 3 n 0 0 chain-id block))
                  (list* "code.idx" (out-close oi 6 n 0 0 chain-id block)))
            n)))

(defun finish-manifest (dir head counts files provenance)
  "Write DIR's MANIFEST.sexp: HEAD (the leading fields), COUNTS, FILES (name bytes fnv),
   PROVENANCE, the creation time and the content hash; fsync it and DIR. Returns it."
  (let ((manifest (append head
                          (list :counts counts
                                :files (sort (copy-list files) #'string< :key #'first)
                                :provenance (or provenance "")
                                :created (multiple-value-bind (s mi h d mo y) (decode-universal-time (get-universal-time) 0)
                                           (format nil "~4,'0D-~2,'0D-~2,'0DT~2,'0D:~2,'0D:~2,'0DZ" y mo d h mi s))))))
    (setf manifest (append manifest (list :content-hash (snap-content-hash manifest))))
    (with-open-file (f (merge-pathnames "MANIFEST.sexp" dir) :direction :output
                                                             :if-exists :supersede :if-does-not-exist :create)
      (let ((*print-pretty* nil) (*print-case* :downcase)) (prin1 manifest f) (terpri f))
      (finish-output f)
      (sb-posix:fsync (sb-sys:fd-stream-fd f)))
    (fsync-path dir)
    manifest))

(defun snap-publish (parent n tmpdir &key (final (snap-path parent n)))
  "Rename the finished TMPDIR to FINAL (default PARENT/snap-N) atomically (an existing one
   is moved aside first and deleted after), then fsync PARENT. Returns the final path."
  (let* ((fin (string-right-trim "/" (namestring final)))
         (old (format nil "~A/.old-~A" (string-right-trim "/" (namestring (pathname parent)))
                      (subseq fin (1+ (position #\/ fin :from-end t))))))
    (when (probe-file final) ; @veil snap-publish/probe
      (sb-posix:rename fin old)) ; @veil snap-publish/aside
    (sb-posix:rename (string-right-trim "/" (namestring tmpdir)) fin) ; @veil snap-publish/rename
    (fsync-path parent)
    (when (probe-file old)
      (delete-tree old))
    final))

(defun layer-codes (layers)
  "The codes LAYERS hold, as an alist of (codehash . octets)."
  (let ((codes '()))
    (dolist (l layers codes)
      (snap-map-codes l (lambda (hash off len sap)
                          (let ((v (make-array len :element-type '(unsigned-byte 8))))
                            (dotimes (i len) (setf (aref v i) (sb-sys:sap-ref-8 sap (+ off i))))
                            (push (cons hash v) codes)))))))

;;; ---------------------------------------------------------------- the persisted fence
;;;
;;; <name>.fnc: the header (table 7 accounts, 8 storage; count = nodes), then the nodes,
;;; root first, each followed by its kids' subtrees in bucket order:
;;;   bit u32 · r u32 · nkids u32 · a[2^r + 1] u32 · nkids × (bucket u32 · offset u64)
;;; OFFSET: the kid's node, in bytes from the end of the header. No fence (an empty table):
;;; no nodes. A node whose entries are u64 (`fence-node`: its records reach 2^32) has bit 31
;;; of its r word set, and a[] is u64.

(defun out-int (o n width)
  (out-room o width)
  (put-be (out-buf o) (out-pos o) n width)
  (incf (out-pos o) width))

(defun fence-kid-list (f)
  (and (fence-kids f)
       (sort (loop for p being the hash-keys of (fence-kids f) using (hash-value k) collect (cons p k))
             #'< :key #'car)))

(defun fence-entry-bytes (f) (if (fence-wide-p (fence-a f)) 8 4))

(defun fence-node-bytes (f)
  (+ 12 (* (fence-entry-bytes f) (1+ (ash 1 (fence-r f)))) (* 12 (hash-table-count (or (fence-kids f) (make-hash-table))))))

(defun fence-tree-bytes (f)
  (+ (fence-node-bytes f) (loop for (nil . k) in (fence-kid-list f) sum (fence-tree-bytes k))))

(defun write-fence-file (path table f chain-id block)
  "Persist the fence F (NIL: none) at PATH. Returns (bytes fnv-hex)."
  (let ((o (make-out path)) (nodes 0))
    (labels ((emit (f at)
               (incf nodes)
               (let ((kids (fence-kid-list f)) (a (fence-a f)) (w (fence-entry-bytes f)))
                 (out-int o (fence-bit f) 4) (out-int o (+ (fence-r f) (if (= w 8) (ash 1 31) 0)) 4)
                 (out-int o (length kids) 4)
                 (dotimes (i (length a)) (out-int o (aref a i) w))
                 (let ((child (+ at (fence-node-bytes f))))
                   (dolist (pk kids)
                     (out-int o (car pk) 4) (out-int o child 8)
                     (incf child (fence-tree-bytes (cdr pk)))))
                 (let ((child (+ at (fence-node-bytes f))))
                   (dolist (pk kids)
                     (emit (cdr pk) child)
                     (incf child (fence-tree-bytes (cdr pk))))))))
      (when f (emit f 0)))
    (out-close o table nodes 0 0 chain-id block)))

(defun read-fence-file (path)
  "The fence persisted at PATH (`write-fence-file`), or NIL for none."
  (let ((m (map-file path)))
    (unwind-protect
         (let ((sap (mapping-sap m)))
           (labels ((node (at)
                      (let* ((o (+ +header+ at)) (rw (sap-be sap (+ o 4) 4))
                             (r (ldb (byte 31 0) rw)) (w (if (logbitp 31 rw) 8 4)) (nkids (sap-be sap (+ o 8) 4))
                             (a (make-fence-vec (1+ (ash 1 r)) (= w 8)))
                             (f (%make-fence a (sap-be sap o 4) r)))
                        (dotimes (i (length a)) (setf (aref a i) (sap-be sap (+ o 12 (* w i)) w)))
                        (let ((ko (+ o 12 (* w (length a)))))
                          (dotimes (k nkids f)
                            (setf (gethash (sap-be sap (+ ko (* 12 k)) 4)
                                           (or (fence-kids f) (setf (fence-kids f) (make-hash-table))))
                                  (node (sap-be sap (+ ko (* 12 k) 4) 8))))))))
             (and (plusp (sap-be sap 16 8)) (node 0))))
      (unmap m))))

;;; ---------------------------------------------------------------- the writer
;;;
;;; (make-writer dir chain-id block root &key parent expect), then the records in key order:
;;; for each account, its slots (`writer-slot`, ascending hslot), then its record
;;; (`writer-account`); `writer-record` copies a v2 record whole. `writer-finish` writes the
;;; fences, the code tables and the manifest (the directory complete, not yet published).
;;; The writer checks S4 (strictly ascending keys), S5 (no slot without its account record:
;;; an account's slots come right before it) and, in a base, S2 (no zero slot); S1, which
;;; accounts a base holds, is its caller's. PARENT: a layer over block P (tombstones and the
;;; WIPED flag allowed). EXPECT (accounts slots): about how many records will come, which
;;; sizes the fences' top levels built during the pass; a low guess costs a re-read of the
;;; records at the end, except that a table reaching 2^32 records under a guess below that
;;; is an error (the pass's entries are u32). The fence is the same either way (`build-fence`
;;; over the files), so the content hash does not depend on the guess.

(defstruct (ffill (:constructor make-ffill (expect &aux (r (fence-radix expect))
                                                        (a (make-fence-vec (1+ (ash 1 r)) (>= expect *fence-u32-limit*)))
                                                        (cap (if (fence-wide-p a) most-positive-fixnum *fence-u32-limit*)))))
  (r 0 :type fixnum) (a nil :type fence-vec)
  (cap 0 :type fixnum)                  ; the record count its entries cannot hold
  (p 0 :type fixnum) (n 0 :type fixnum))

(defun ffill-note (ff sap off klen)
  "The next record (key at SAP+OFF) has been emitted: fill the buckets up to its own."
  (declare (type fixnum off klen) (optimize (speed 3) (safety 0)))
  (let ((b (sap-bits sap off 0 (ffill-r ff) klen)) (a (ffill-a ff)) (n (ffill-n ff)))
    (declare (type fixnum b n))
    (when (>= (1+ n) (ffill-cap ff))
      (error "fence: record ~D, and the writer's estimate gave this table a u32 fence (EXPECT too low)" n))
    (loop while (<= (ffill-p ff) b) do (setf (aref a (ffill-p ff)) n) (incf (ffill-p ff)))
    (setf (ffill-n ff) (1+ n))))

(defun ffill-fence (ff)
  "The top node of the fence over the records noted, at the radix `fence-radix` picks for
   their count (the pass's own subsampled), or NIL when the pass's radix is coarser than
   that (a low estimate) or there are none."
  (let ((n (ffill-n ff)) (r (ffill-r ff)) (a (ffill-a ff)))
    (when (and (plusp n) (>= r (fence-radix n)))
      (loop while (<= (ffill-p ff) (ash 1 r)) do (setf (aref a (ffill-p ff)) n) (incf (ffill-p ff)))
      (let* ((rf (fence-radix n)) (sh (- r rf))
             (b (make-fence-vec (1+ (ash 1 rf)) (>= n *fence-u32-limit*))))
        (dotimes (p (length b)) (setf (aref b p) (aref a (ash p sh))))
        (%make-fence b 0 rf)))))

(defstruct (writer (:constructor %make-writer))
  dir chain-id block root parent accts slots afill sfill
  (n-acct 0 :type fixnum) (n-slot 0 :type fixnum)
  (akey nil) (skey nil)                 ; the last keys emitted
  (pending nil))                        ; the haddr whose slots came before its account record

(defun make-writer (dir chain-id block root &key parent (expect '(0 0)))
  (ensure-directories-exist (merge-pathnames "x" (pathname dir)))
  (%make-writer :dir (pathname dir) :chain-id chain-id :block block :root root :parent parent
                :accts (make-out (merge-pathnames "accounts.dat" (pathname dir)))
                :slots (make-out (merge-pathnames "storage.dat" (pathname dir)))
                :afill (make-ffill (first expect)) :sfill (make-ffill (second expect))))

(defun key-hex (buf pos n) (format nil "~{~(~2,'0X~)~}" (coerce (subseq buf pos (+ pos n)) 'list)))

(defun writer-put (w table fill)
  "Emit one record of TABLE: (FILL buf pos) writes its bytes at BUF[POS]."
  (let* ((acct (eq table :accounts))
         (o (if acct (writer-accts w) (writer-slots w)))
         (recsize (if acct +acct-rec-2+ +slot-rec-2+)) (klen (if acct 32 64)))
    (out-room o recsize)
    (let ((buf (out-buf o)) (pos (out-pos o)))
      (funcall fill buf pos)
      (let ((last (if acct (writer-akey w) (writer-skey w))))
        (when (and last (not (minusp (sb-sys:with-pinned-objects (buf)
                                        (cmp-key last (sb-sys:vector-sap buf) pos klen)))))
          (error "v2 writer: ~(~A~) key ~A after ~A (S4: strictly ascending)"
                 table (key-hex buf pos klen) (key-hex last 0 klen)))
        (if last (replace last buf :start2 pos :end2 (+ pos klen))
            (let ((k (subseq buf pos (+ pos klen)))) (if acct (setf (writer-akey w) k) (setf (writer-skey w) k)))))
      (let ((pending (writer-pending w)))
        (if acct
            (when pending
              (unless (zerop (sb-sys:with-pinned-objects (buf) (cmp-key pending (sb-sys:vector-sap buf) pos 32)))
                (error "v2 writer: slots of ~A without its account record (S5)" (key-hex pending 0 32)))
              (setf (writer-pending w) nil))
            (progn
              (cond ((null pending) (setf (writer-pending w) (subseq buf pos (+ pos 32))))
                    ((not (zerop (sb-sys:with-pinned-objects (buf) (cmp-key pending (sb-sys:vector-sap buf) pos 32))))
                     (error "v2 writer: slots of ~A without its account record (S5)" (key-hex pending 0 32))))
              (when (and (null (writer-parent w))
                         (sb-sys:with-pinned-objects (buf) (zero-bytes-p (sb-sys:vector-sap buf) (+ pos 64) 32)))
                (error "v2 writer: a zero slot in a base (S2), at ~A" (key-hex buf pos 64))))))
      (sb-sys:with-pinned-objects (buf)
        (ffill-note (if acct (writer-afill w) (writer-sfill w)) (sb-sys:vector-sap buf) pos klen))
      (incf (out-pos o) recsize)
      (if acct (incf (writer-n-acct w)) (incf (writer-n-slot w))))))

(defun writer-account (w hkey addr flags nonce balance codehash)
  "The account record: HKEY (32 octets, keccak(ADDR)), ADDR (an integer), FLAGS (bit 0
   EXISTS, bit 2 WIPED), NONCE, BALANCE, CODEHASH (integers)."
  (writer-put w :accounts
              (lambda (buf pos)
                (replace buf hkey :start1 pos :end2 32)
                (put-be buf (+ pos 32) addr 20) (put-be buf (+ pos 52) flags 4) (put-be buf (+ pos 56) nonce 8)
                (put-be buf (+ pos 64) balance 32) (put-be buf (+ pos 96) codehash 32))))

(defun writer-slot (w haddr hslot value)
  "The slot record: HADDR, HSLOT (32 octets each), VALUE (an integer; 0 only in a layer)."
  (writer-put w :storage
              (lambda (buf pos)
                (replace buf haddr :start1 pos :end2 32) (replace buf hslot :start1 (+ pos 32) :end2 32)
                (put-be buf (+ pos 64) value 32))))

(defun writer-record (w table sap off &key flags)
  "A v2 record of TABLE copied whole from SAP+OFF; FLAGS: an account's flag word instead."
  (writer-put w table
              (lambda (buf pos)
                (dotimes (i (if (eq table :accounts) +acct-rec-2+ +slot-rec-2+))
                  (setf (aref buf (+ pos i)) (sb-sys:sap-ref-8 sap (+ off i))))
                (when flags (put-be buf (+ pos 52) flags 4)))))

(defun writer-finish (w codes &key base provenance)
  "Close the data files, write their fences (the top levels built in the pass, the kids of
   the buckets over +FENCE-SPLIT+ records from the records just written; after a low
   estimate, the whole fence from the records written), the code tables
   (BASE's codes, if any, and CODES: `write-codes`) and the manifest. Returns the manifest."
  (when (writer-pending w)
    (error "v2 writer: slots of ~A without its account record (S5)" (key-hex (writer-pending w) 0 32)))
  (let* ((dir (writer-dir w)) (cid (writer-chain-id w)) (blk (writer-block w))
         (files (list (list* "accounts.dat" (out-close (writer-accts w) 1 (writer-n-acct w) +acct-rec-2+ 0 cid blk))
                      (list* "storage.dat" (out-close (writer-slots w) 2 (writer-n-slot w) +slot-rec-2+ 0 cid blk)))))
    (loop for (name data ff recsize klen table) in `(("accounts" "accounts.dat" ,(writer-afill w) ,+acct-rec-2+ 32 7)
                                                      ("storage" "storage.dat" ,(writer-sfill w) ,+slot-rec-2+ 64 8))
          do (let ((f (ffill-fence ff)) (fnc (format nil "~A.fnc" name)) (n (ffill-n ff)))
               (when (plusp n)
                 (let ((m (map-file (merge-pathnames data dir))))
                   (unwind-protect (setf f (if f
                                               (fence-split! f (mapping-sap m) recsize klen m)
                                               (build-fence m recsize klen n t)))
                     (unmap m))))
               (push (list* fnc (write-fence-file (merge-pathnames fnc dir) table f cid blk)) files)))
    (multiple-value-bind (code-files n) (write-codes dir cid blk base codes)
      (finish-manifest dir
                       (list* :version 2 :key-order :hashed :chain-id cid :block blk :state-root (writer-root w)
                              (and (writer-parent w) (list :kind :layer :parent (writer-parent w))))
                       (list :accounts (writer-n-acct w) :slots (writer-n-slot w) :codes n)
                       (append files code-files)
                       provenance))))

;;; ---------------------------------------------------------------- reading a stack
;;;
;;; By hashed key, every read a `compose-range` over the sources' runs: the layers newest
;;; first, then the base (Lean `viewRange_acct`, `viewRange_slot`), but for one slot
;;; (`view-slot-h`, Lean `lookupSlot`). A layer the key's filter rules out holds no record for
;;; it, and (FieldsCover) no slot of it either.

(defun acct-flags-h (s hkey)
  "(values present flags) of S's account record with key HKEY (32 octets)."
  (when (maybe-holds-p s hkey)
    (let ((i (find-record (snap-acct s) (snap-acct-fence s) (snap-n-accounts s) +acct-rec-2+ hkey 32)))
      (and i (values t (sap-be (mapping-sap (snap-acct s)) (+ +header+ (* i +acct-rec-2+) 52) 4))))))

(defun slot-runs (layers base hkey lo hi)
  "Lean `slotFns`: the runs of HKEY's slots in [LO, HI) (64-octet keys) from each layer
   holding HKEY's account record, newest first, up to the first that WIPED it, then from
   BASE."
  (let ((runs '()))
    (dolist (l layers)
      (multiple-value-bind (present flags) (acct-flags-h l hkey)
        (when present
          (push (snap-run l :storage lo hi (logtest +flag-wiped+ flags)) runs)
          (when (logtest +flag-wiped+ flags) (return-from slot-runs (nreverse runs))))))
    (when base (push (snap-run base :storage lo hi) runs))
    (nreverse runs)))

(defun storage-range (hkey) (key-range (octets->int hkey) 256 64))

(defun view-map-storage-h (layers base hkey fn)
  "FN (hslot value) for every nonzero slot of the account HKEY in the view, ascending by
   HSLOT (fresh 32-octet vectors). Returns their count."
  (multiple-value-bind (lo hi) (storage-range hkey)
    (compose-range (slot-runs layers base hkey lo hi)
                   (lambda (sap off)
                     (let ((k (make-array 32 :element-type '(unsigned-byte 8))))
                       (dotimes (i 32) (setf (aref k i) (sb-sys:sap-ref-8 sap (+ off 32 i))))
                       (funcall fn k (sap-be sap (+ off 64) 32))))
                   :drop-zero 64)))

(defun view-slot-h (layers base hkey hslot)
  "Lean `lookupSlot`: the value of slot HSLOT of the account HKEY (32 octets each) in the
   view, 0 when absent. The newest layer holding the slot's record decides (a tombstone
   reads 0); one that WIPED the account answers 0; else BASE. A layer is read only when its
   filter admits the account and then the slot or the wipe (Lean
   `applyAll_filter_slot_superset`): about one probe per read, whatever the depth."
  (let ((key (concatenate '(simple-array (unsigned-byte 8) (*)) hkey hslot)))
    (flet ((slot-at (s)
             (let ((i (find-record (snap-slot-map s) (snap-slot-fence s) (snap-n-slots s) +slot-rec-2+ key 64)))
               (and i (sap-be (mapping-sap (snap-slot-map s)) (+ +header+ (* i +slot-rec-2+) 64) 32)))))
      (multiple-value-bind (ha ga) (key-hash +tag-account+ hkey)
        (multiple-value-bind (hw gw) (key-hash +tag-wiped+ hkey)
          (multiple-value-bind (hs gs) (key-hash +tag-slot+ hkey hslot)
            (dolist (l layers (or (and base (slot-at base)) 0))
              (when (maybe-p l ha ga)
                (let ((v (and (maybe-p l hs gs t) (slot-at l))))
                  (when v (return v)))
                (when (and (maybe-p l hw gw) (logtest +flag-wiped+ (or (nth-value 1 (acct-flags-h l hkey)) 0)))
                  (return 0))))))))))

(defun lookup-account-h (layers base hkey)
  "Lean `lookupAcct` by hashed key HKEY (32 octets): (values present nonce balance codehash
   mark addr) of the newest record of the account in LAYERS (newest first) or BASE, whose
   mark is its exists-empty flag; ADDR, the record's address field (0 where an import did
   not know it)."
  (multiple-value-bind (h g) (key-hash +tag-account+ hkey)
    (dolist (s (if base (append layers (list base)) layers) (values nil 0 0 +empty-code-hash+ nil 0))
      (when (maybe-p s h g)
        (let ((i (find-record (snap-acct s) (snap-acct-fence s) (snap-n-accounts s) +acct-rec-2+ hkey 32)))
          (when i
            (let* ((sap (mapping-sap (snap-acct s))) (off (+ +header+ (* i +acct-rec-2+))))
              (return (values t (sap-be sap (+ off 56) 8) (sap-be sap (+ off 64) 32) (sap-be sap (+ off 96) 32)
                              (logtest +flag-exists-empty+ (sap-be sap (+ off 52) 4)) (sap-be sap (+ off 32) 20))))))))))

(defun view-account-h (layers base hkey)
  "Lean `view` at HKEY (32 octets): (values found addr nonce balance codehash
   exists-empty), S1 applied to the newest record of the account."
  (multiple-value-bind (present nonce balance codehash mark addr) (lookup-account-h layers base hkey)
    (let ((empty (and present (zerop nonce) (zerop balance) (= codehash +empty-code-hash+))))
      (cond ((not present) (values nil 0 0 0 +empty-code-hash+ nil))
            ((not empty) (values t addr nonce balance codehash nil))
            ((or mark (view-has-storage-h layers base hkey)) (values t addr 0 0 codehash t))
            (t (values nil 0 0 0 +empty-code-hash+ nil))))))

(defun view-has-storage-h (layers base hkey)
  (view-map-storage-h layers base hkey (lambda (k v) (declare (ignore k v)) (return-from view-has-storage-h t)))
  nil)

(defun compose-accounts-2 (layers base lo hi slot-fn acct-fn &key keep-zero release)
  "The one pass over a version 2 stack, LAYERS (snaps, newest first) over BASE (or NIL),
   for the accounts whose hashed key is in [LO, HI) (32 octets; NIL: unbounded), in key
   order: per account any source holds, first its slots composed over their sources
   (`slot-runs`: newest wins, up to the first source that wiped the account) to
   (SLOT-FN sap off), ascending by hslot, tombstones dropped unless KEEP-ZERO; then
   (ACCT-FN sap off nslots wiped): the newest record of the account, the count of slots
   passed to SLOT-FN, and whether a composed layer wiped the account (SLOT-FN NIL: the slots
   are not read at all; NSLOTS and WIPED NIL). BASE's slots are read
   by a cursor (they come in the accounts' order, S5 checked), the layers' through their
   fences. RELEASE: drop BASE's pages behind the cursors (a scan of the whole file)."
  (multiple-value-bind (blo bhi)
      (flet ((k64 (k) (and k (concatenate '(simple-array (unsigned-byte 8) (*)) k (make-array 32 :element-type '(unsigned-byte 8) :initial-element 0)))))
        (values (k64 lo) (k64 hi)))
    (let* ((brun (and base slot-fn (snap-run base :storage blo bhi)))   ; no slots: no cursor
           (bsap (and base (mapping-sap (snap-slot-map base))))
           (bi (if brun (run-i brun) 0)) (bn (if brun (run-j brun) 0))
           (arel (and release base (+ +header+ (* +acct-rec-2+ (run-i (snap-run base :accounts lo hi))))))
           (srel (+ +header+ (* bi +slot-rec-2+)))
           (hkey (make-array 32 :element-type '(unsigned-byte 8))))
      (declare (type fixnum bi bn srel))
      (flet ((base-at-p (j) (zerop (cmp-key hkey bsap (+ +header+ (* j +slot-rec-2+)) 32))))
        (compose-range
         (mapcar (lambda (s) (snap-run s :accounts lo hi)) (if base (append layers (list base)) layers))
         (lambda (sap off)
           (dotimes (i 32) (setf (aref hkey i) (sb-sys:sap-ref-8 sap (+ off i))))
           (when (and (< bi bn) (plusp (cmp-key hkey bsap (+ +header+ (* bi +slot-rec-2+)) 32)))
             (error "~A: slot record ~D belongs to no account (S5)" (snap-dir base) bi))
           (multiple-value-bind (slo shi) (storage-range hkey)
             (let ((bj bi))
               (declare (type fixnum bj))
               (loop while (and (< bj bn) (base-at-p bj)) do (incf bj))
               (let* ((runs (and slot-fn
                                 (let ((rs (slot-runs layers nil hkey slo shi)))
                                   (if (or (some #'run-stop rs) (= bj bi)) rs
                                       (append rs (list (make-run bsap bi bj +slot-rec-2+ 64)))))))
                      (n (and slot-fn (compose-range runs slot-fn :drop-zero (and (not keep-zero) 64)))))
                 (setf bi bj)
                 (funcall acct-fn sap off n (some #'run-stop runs))
                 (when (and release (>= (- (+ +header+ (* bi +slot-rec-2+)) srel) +release-step+))
                   (release-range (snap-slot-map base) srel (setf srel (+ +header+ (* bi +slot-rec-2+)))))
                 (when (and arel (sb-sys:sap= sap (mapping-sap (snap-acct base))) (>= (- off arel) +release-step+))
                   (release-range (snap-acct base) arel (setf arel off))))))))
        (when (< bi bn) (error "~A: ~D slot records belong to no account (S5)" (snap-dir base) (- bn bi)))))))

(defun write-composed (tmpdir chain-id block root layers base &key parent provenance)
  "Compaction into TMPDIR (not published), one `compose-accounts-2` pass. LAYERS: layer
   snaps, newest first. PARENT NIL (major): the base at BLOCK = BASE with LAYERS applied
   (Lean `view`), tombstones dropped, S1 deciding which accounts it keeps. PARENT P (minor;
   BASE not read): one layer over block P = LAYERS composed (Lean `composeAll`): every
   record kept, tombstones too, each account's existence mark from its newest record and
   WIPED if any composed layer wiped it. Returns the manifest."
  (let* ((base (and (null parent) base))
         (srcs (append layers (and base (list base))))
         (w (make-writer tmpdir chain-id block root :parent parent
                         :expect (list (reduce #'+ srcs :key #'snap-n-accounts) (reduce #'+ srcs :key #'snap-n-slots)))))
    (when base (advise-sequential (snap-acct base)) (advise-sequential (snap-slot-map base)))
    (compose-accounts-2
     layers base nil nil
     (lambda (s o) (writer-record w :storage s o))
     (lambda (sap off nslots wiped)
       (let ((mark (logtest +flag-exists-empty+ (sap-be sap (+ off 52) 4))))
         (if parent
             (writer-record w :accounts sap off :flags (logior (if mark +flag-exists-empty+ 0) (if wiped +flag-wiped+ 0)))
             (let* ((nonce (sap-be sap (+ off 56) 8)) (balance (sap-be sap (+ off 64) 32))
                    (codehash (sap-be sap (+ off 96) 32))
                    (empty (and (zerop nonce) (zerop balance) (= codehash +empty-code-hash+))))
               (when (s1-included-p nonce balance codehash (plusp nslots) mark)
                 (writer-record w :accounts sap off :flags (if empty +flag-exists-empty+ 0)))))))
     :keep-zero parent :release (null parent))
    (when base (release-all (snap-acct base)) (release-all (snap-slot-map base)))
    (writer-finish w (layer-codes layers) :base base :provenance provenance)))

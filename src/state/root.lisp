;;;; state/root.lisp — the state root of a binary snapshot stack (snap-N/ and its layers),
;;;; streaming.
;;;;
;;;;   eita check-root [--parent PID] [--emit-frontier DIR] <snap-dir> [<layer-dir> ...] [threads]
;;;;
;;;; Prints `CL trie root : <hex>` and MATCH / MISMATCH against the manifest's
;;;; :state-root (the header root it was written for); root-check-finish! reads the root
;;;; line. Exit 0 on MATCH. THREADS defaults to the hardware thread count. --parent PID
;;;; (the replay's spawn): exit as soon as process PID is no longer the parent. --emit-frontier
;;;; DIR: the same pass writes the stack's frontier (frontier-N/), published on MATCH only.
;;;;
;;;; MEMORY DOES NOT GROW WITH THE STATE. A trie is never held: leaves arrive in key order
;;;; and go through a STACK TRIE (the open rightmost path, at most 64 frames of 16 child
;;;; references), every node being RLP-encoded and hashed the moment its key range closes —
;;;; the same node encoding as mpt.lisp `patricialise` (Trie.lean), whose items it reuses;
;;;; `Evm.Trie.Stack` is the Lean statement of this build. The snapshot's records are in the
;;;; trie's own order (hashed keys), so one pass over the stack, composed as compaction
;;;; composes it, feeds each account's storage trie and then the account trie (`snapshot-root-2`).

(in-package #:eita.state.root)

(deftype octets () '(simple-array (unsigned-byte 8) (*)))

;;; ------------------------------------------------------------ the stack trie
;;;
;;; Keys are 32 bytes (64 nibbles), pushed in ascending order, all distinct. A frame is a
;;; branch node under construction at nibble DEPTH, holding the finished children (RLP
;;; items as node-ref leaves them: inline or (:bytes hash)) and, above it, an extension
;;; over nibbles [EXT-FROM, DEPTH) of its keys. Frames form the rightmost path: frame
;;; k+1 starts at frame k's depth + 1. The last key pushed is the PENDING leaf, in the
;;; top frame's slot for its nibble, finished when the next key tells where it ends.
;;; BASE is the depth the paths start at (0 for a whole trie; 1 for a top-nibble subtrie).

(defstruct (frame (:constructor make-frame ()))
  (depth 0 :type fixnum) (ext-from 0 :type fixnum)
  (children (make-array 16 :initial-element nil) :type simple-vector))

(defstruct (stack-trie (:constructor %make-stack-trie) (:conc-name st-))
  (base 0 :type fixnum) (n 0 :type fixnum) (sp 0 :type fixnum)
  (prev (eita.mpt:make-nibbles 64) :type octets) (cur (eita.mpt:make-nibbles 64) :type octets)
  (pending nil)
  ;; CAPTURE (nibbles children), when set: called as each frame at nibble depth CAP closes,
  ;; with the nibbles of a key under it (its prefix is their first CAP) and its 16 finished
  ;; children: under DenseAbove CAP+1 they are the frontier at CAP+1 (`frontier-capture`)
  (cap -1 :type fixnum) (capture nil)
  (frames (coerce (loop repeat 65 collect (make-frame)) 'simple-vector) :type simple-vector))

(defun make-stack-trie (&optional (base 0)) (st-reset (%make-stack-trie) base))

(defun st-reset (st base)
  (setf (st-base st) base (st-n st) 0 (st-sp st) 0 (st-pending st) nil)
  st)

(defvar *empty-item* (eita.mpt:rlp-bytes (make-array 0 :element-type '(unsigned-byte 8))))

(declaim (inline nibbles-of))
(defun nibbles-of (key off out)
  (declare (type octets key out) (type fixnum off) (optimize (speed 3) (safety 0)))
  (dotimes (i 32)
    (let ((b (aref key (+ off i))))
      (setf (aref out (* 2 i)) (ash b -4) (aref out (1+ (* 2 i))) (logand b 15)))))

(defun leaf-item (nibs from value)
  (eita.mpt:rlp-list (eita.mpt:rlp-bytes (eita.mpt:hex-prefix nibs t from 64))
                      (eita.mpt:rlp-bytes value)))

(defun st-top (st) (aref (st-frames st) (1- (st-sp st))))

(defun st-open (st depth ext-from)
  "Push a frame at DEPTH; the pending leaf (which must exist) becomes its first child."
  (unless (st-pending st) (error "stack trie: a frame opened under no pending leaf"))
  (let ((f (aref (st-frames st) (st-sp st))))
    (incf (st-sp st))
    (setf (frame-depth f) depth (frame-ext-from f) ext-from)
    (fill (frame-children f) nil)
    (st-place-pending st f)
    f))

(defun st-place-pending (st f)
  "Finish the pending leaf (if any) as a child of F: its path is what follows F's depth."
  (let ((v (st-pending st)))
    (when v
      (let ((prev (st-prev st)) (d (frame-depth f)))
        (setf (aref (frame-children f) (aref prev d)) (eita.mpt:node-ref (leaf-item prev (1+ d) v))
              (st-pending st) nil)))))

(defun st-close (st f from)
  "F's node: its branch, under an extension over nibbles [FROM, depth) when FROM < depth.
   Every key of F shares those nibbles, the last one pushed among them."
  (when (= (frame-depth f) (st-cap st)) (funcall (st-capture st) (st-prev st) (frame-children f)))
  (let ((branch (eita.mpt:rlp-list*
                 (nconc (loop for c across (frame-children f) collect (or c *empty-item*))
                        (list *empty-item*)))))
    (if (< from (frame-depth f))
        (eita.mpt:rlp-list (eita.mpt:rlp-bytes (eita.mpt:hex-prefix (st-prev st) nil from (frame-depth f)))
                            (eita.mpt:node-ref branch))
        branch)))

(defun st-push (st key off value)
  "Add the key at KEY[OFF, OFF+32) -> VALUE (its already RLP-encoded bytes). Keys come in
   ascending order."
  (declare (type octets key) (type fixnum off))
  (let ((cur (st-cur st)) (prev (st-prev st)) (base (st-base st)))
    (declare (type octets cur prev) (type fixnum base))
    (nibbles-of key off cur)
    (unless (zerop (st-n st))
      (let ((l (loop for d of-type fixnum from base below 64
                     while (= (aref prev d) (aref cur d)) finally (return d))))
        (declare (type fixnum l))
        (when (= l 64) (error "stack trie: duplicate key ~A" (eita.mpt:bytes->hex (subseq key off (+ off 32)))))
        (loop
          (when (zerop (st-sp st))        ; two keys so far: they split at L
            (st-open st l base) (return))
          (let* ((top (st-top st)) (d (frame-depth top)) (e (frame-ext-from top)))
            (declare (type fixnum d e))
            (cond ((> l d) (st-open st l (1+ d)) (return))     ; under the pending leaf
                  ((= l d) (st-place-pending st top) (return)) ; a sibling in TOP
                  (t                                           ; L is above TOP: close it
                   (st-place-pending st top)
                   (let ((node (st-close st top (max e (1+ l)))))
                     (decf (st-sp st))
                     (cond ((>= l e)
                            ;; the split is inside TOP's extension: a branch at L takes
                            ;; its place (same extension start) with TOP's node under it
                            (let ((f (aref (st-frames st) (st-sp st))))
                              (incf (st-sp st))
                              (setf (frame-depth f) l (frame-ext-from f) e)
                              (fill (frame-children f) nil)
                              (setf (aref (frame-children f) (aref prev l)) (eita.mpt:node-ref node))
                              (return)))
                           (t ; TOP is complete: it is the child of the frame below
                            (let ((below (st-top st)))
                              (setf (aref (frame-children below) (aref prev (frame-depth below)))
                                    (eita.mpt:node-ref node))))))))))))
    (setf (st-pending st) value)
    (rotatef (st-prev st) (st-cur st))
    (incf (st-n st))
    st))

(defun st-finish (st)
  "The root node's RLP item (as `patricialise` would return it), or NIL for no keys."
  (cond ((zerop (st-n st)) nil)
        ((zerop (st-sp st)) (leaf-item (st-prev st) (st-base st) (st-pending st)))
        (t (st-place-pending st (st-top st))
           (loop (let* ((top (st-top st)) (node (st-close st top (frame-ext-from top))))
                   (decf (st-sp st))
                   (when (zerop (st-sp st)) (return node))
                   (let ((below (st-top st)))
                     (setf (aref (frame-children below) (aref (st-prev st) (frame-depth below)))
                           (eita.mpt:node-ref node))))))))

(defun st-root-bytes (item)
  "Trie.rootBytes: keccak of the root node's encoding, however short; empty -> emptyRoot."
  (if item (eita.mpt:%keccak (eita.mpt:rlp-encode item)) (eita.mpt:empty-root-bytes)))

;;; ------------------------------------------------------------ bytes

(defun minimal-be (sap off width)
  "The WIDTH bytes at SAP+OFF without leading zeros, as a fresh octet vector."
  (declare (type sb-sys:system-area-pointer sap) (type fixnum off width) (optimize (speed 3) (safety 0)))
  (let ((s (loop for i of-type fixnum from 0 below width while (zerop (sb-sys:sap-ref-8 sap (+ off i))) count t)))
    (declare (type fixnum s))
    (let ((v (make-array (- width s) :element-type '(unsigned-byte 8))))
      (dotimes (i (length v) v) (setf (aref v i) (sb-sys:sap-ref-8 sap (+ off s i)))))))

(defun copy-sap (sap off n out &optional (start 0))
  (declare (type sb-sys:system-area-pointer sap) (type octets out) (type fixnum off n start)
           (optimize (speed 3) (safety 0)))
  (dotimes (i n out) (setf (aref out (+ start i)) (sb-sys:sap-ref-8 sap (+ off i)))))

;;; ------------------------------------------------------------ a worker's scratch

(defstruct (worker (:constructor make-worker ()))
  (trie (make-stack-trie)))

;;; ------------------------------------------------------------ the frontier
;;;
;;; lean/Evm/Trie/Frontier.lean, one to one. A trie's frontier at depth D is the reference to
;;; the subtrie under every D-nibble prefix (`subRef`; NIL where no key has the prefix). Under
;;; DenseAbove D (every prefix shorter than D with keys under it is a branch with two or more
;;; children) the root node is the dense branches over the frontier (`assemble` over `refAt`;
;;; `patricialise_assemble`, stated in Lean, is checked by tests/frontier.lisp against
;;; `eita.mpt:trie-root`). Prefixes are integers, frontier vectors are indexed by them.

(defun frontier-subref (st)
  "Lean `subRef`: the reference a parent branch holds for the subtrie of the keys ST was
   fed (a stack trie whose base depth is the prefix's length), NIL when it was fed none."
  (let ((item (st-finish st)))
    (and item (eita.mpt:node-ref item))))

(defun dense-above-p (d nonempty)
  "Lean `DenseAbove D`, from the frontier's shape: NONEMPTY (16^D generalized booleans, by
   prefix) has, at every level above D, no prefix with exactly one non-empty child."
  (let ((level nonempty))
    (loop for k from d downto 1
          do (let ((up (make-array (expt 16 (1- k)) :initial-element nil)))
               (dotimes (q (length up))
                 (let ((n (loop for i below 16 count (aref level (+ (* 16 q) i)))))
                   (when (= n 1) (return-from dense-above-p nil))
                   (setf (aref up q) (plusp n))))
               (setf level up)))
    t))

(defun branch-item (ref start)
  "The branch node over the references (REF i), i in [START, START+16) (NIL: none)."
  (eita.mpt:rlp-list* (nconc (loop for i from start below (+ start 16) collect (or (funcall ref i) *empty-item*))
                             (list *empty-item*))))

(defun assemble (d refs)
  "Lean `assemble`: the root node over the frontier REFS (16^D references by prefix, NIL
   for none, D >= 1): the branch over the references one level down, where the reference at
   a prefix above the frontier is the branch over its 16 children, referenced, or NIL when
   they are all absent (Lean `refAt`)."
  (flet ((branch (v start) (branch-item (lambda (i) (aref v i)) start)))
    (let ((level refs))
      (loop for k from d above 1
            do (let ((up (make-array (expt 16 (1- k)) :initial-element nil)))
                 (dotimes (q (length up))
                   (when (loop for i below 16 thereis (aref level (+ (* 16 q) i)))
                     (setf (aref up q) (eita.mpt:node-ref (branch level (* 16 q))))))
                 (setf level up)))
      (branch level 0))))

;;; ------------------------------------------------------------ split roots

(defun split-root (ngroups nonempty feed nthreads)
  "The root item of a trie whose keys come in NGROUPS groups, by their top nibble (16) or
   top byte (256), in key order: (FEED st g w) pushes group G's keys into the stack trie
   ST in order, (NONEMPTY g) says it may have some (a group it names that pushes none, as
   a composed stack's can, is then empty). Under DenseAbove at the groups' depth (1 or 2)
   the groups' subtries are built in parallel, the frontier, and the root assembled over
   it; otherwise one stack trie (base 0) takes the groups in order."
  (let* ((d (if (= ngroups 16) 1 2))
         (flags (let ((v (make-array ngroups))) (dotimes (g ngroups v) (setf (aref v g) (and (funcall nonempty g) t))))))
    (flet ((serial ()
             (let ((w (make-worker)) (st (make-stack-trie 0)))
               (dotimes (g ngroups) (when (aref flags g) (funcall feed st g w)))
               (st-finish st))))
      (if (and (find t flags) (dense-above-p d flags))
          (let ((refs (make-array ngroups :initial-element nil)))
            (run-pool nthreads ngroups
                      (lambda (g w)
                        (when (aref flags g)
                          (let ((st (st-reset (worker-trie w) d)))
                            (funcall feed st g w)
                            (setf (aref refs g) (frontier-subref st))))))
            (if (and (some #'identity refs) (dense-above-p d refs)) (assemble d refs) (serial)))
          (serial)))))

;;; ------------------------------------------------------------ the worker pool

(defstruct (counter (:constructor make-counter ())) (next 0 :type sb-ext:word))

(defun run-pool (nthreads ntasks fn)
  "Call FN on each task index 0..NTASKS-1 and the calling worker's scratch, from
   NTHREADS threads (a pool of 1 is the serial path). An error in a worker is re-signalled
   here once every thread has stopped."
  (let* ((c (make-counter)) (lock (sb-thread:make-mutex)) (failure nil)
         (threads
           (loop repeat (max 1 (min nthreads ntasks))
                 collect (sb-thread:make-thread
                          (lambda ()
                            (let ((w (make-worker)))
                              (handler-case
                                  (loop (let ((i (sb-ext:atomic-incf (counter-next c))))
                                          (when (or (>= i ntasks) failure) (return))
                                          (funcall fn i w)))
                                (error (e)
                                  (sb-thread:with-mutex (lock) (setf failure (or failure e)))))))
                          :name "snapshot-root worker"))))
    (mapc #'sb-thread:join-thread threads)
    (when failure (error failure))))

;;; ------------------------------------------------------------ frontier-N/ on disk
;;;
;;; docs/state-snapshot-format.md §7: what the incremental check starts from. The full pass
;;; writes it as it goes, reading nothing more. A trie with a frontier depth d
;;; (`frontier-depth`) CAPTUREs the children of its frames at depth d-1: under DenseAbove d
;;; they are its frontier (Lean `build_emits_frontier`). The levels above are hashed from it
;;; (`frontier-levels`, Lean `refAt`), and a trie is written only when they give the root
;;; the pass computed: else a contract gets no region (it is rebuilt whole) and the account
;;; trie no frontier. A level holds 16^k entries of 32 bytes by prefix, zero for no keys.
;;; The 16 groups write parts (part-G.frt/.dir/.roots) that the finish joins in key order.

(defconstant +region-min+ 128 "A trie of fewer leaves has no frontier: it is rebuilt whole.")

(defun frontier-depth (n)
  "The frontier depth of a trie of N leaves: round(log16(N/32)), at most 6; 0 (none) under
   +REGION-MIN+."
  (if (< n +region-min+) 0 (min 6 (round (log (/ n 32d0) 16)))))

(defun frontier-capture (level d)
  "A stack trie's CAPTURE writing its frontier at depth D into LEVEL (32·16^D octets). A
   child that is not a 32-byte reference stays zero: the root check then fails."
  (lambda (nibs children)
    (let ((q (loop with q = 0 for j below (1- d) do (setf q (+ (* 16 q) (aref nibs j))) finally (return q))))
      (dotimes (i 16)
        (let ((c (aref children i)))
          (when (and c (eq (car c) :bytes) (= 32 (length (cdr c))))
            (replace level (cdr c) :start1 (* 32 (+ (* 16 q) i)))))))))

(defun ref-at (level i)
  (let ((o (* 32 i)))
    (and (find-if-not #'zerop level :start o :end (+ o 32)) (eita.mpt:rlp-bytes (subseq level o (+ o 32))))))

(defun frontier-levels (level)
  "(values levels root-bytes): the frontier LEVEL (depth d) and the levels d-1..1 hashed from
   it, bottom first (Lean `refAt`), and the root: the branch over level 1 (Lean `assemble`)."
  (let ((levels (list level)))
    (loop while (> (length (first levels)) 512)
          do (let* ((v (first levels)) (up (make-array (floor (length v) 16) :element-type '(unsigned-byte 8) :initial-element 0)))
               (dotimes (q (floor (length v) 512))
                 (when (find-if-not #'zerop v :start (* 512 q) :end (* 512 (1+ q)))
                   (replace up (eita.mpt:%keccak (eita.mpt:rlp-encode (branch-item (lambda (i) (ref-at v i)) (* 16 q))))
                            :start1 (* 32 q))))
               (push up levels)))
    (values (reverse levels)
            (eita.mpt:%keccak (eita.mpt:rlp-encode (branch-item (lambda (i) (ref-at (first levels) i)) 0))))))

(defstruct (fout (:constructor %make-fout)) tmp final d level (parts (make-array 16 :initial-element nil)))
(defstruct (fpart (:constructor %make-fpart))
  frt dir roots (idx (make-array 65536 :element-type '(unsigned-byte 32) :initial-element 0))
  (regions 0) (roots-n 0) (whole 0) (by-depth (make-array 7 :initial-element 0)))

(defun make-fout (final srcs)
  "The frontier the pass over SRCS writes, to be published as FINAL; NIL (said) when the
   account trie is too small to have one at depth 2 or more."
  (let* ((n (reduce #'+ srcs :key #'eita.state.snapshot:snap-n-accounts)) (d (frontier-depth n))
         (f (string-right-trim "/" (namestring final))) (p (1+ (or (position #\/ f :from-end t) -1)))
         (tmp (format nil "~A.tmp-~A/" (subseq f 0 p) (subseq f p))))
    (if (< d 2)
        (progn (format t "frontier: none (~D accounts: rebuilt whole)~%" n) nil)
        (progn (sb-ext:run-program "rm" (list "-rf" tmp) :search t)
               (ensure-directories-exist tmp)
               (%make-fout :tmp tmp :final (format nil "~A/" f) :d d
                           :level (make-array (* 32 (expt 16 d)) :element-type '(unsigned-byte 8) :initial-element 0))))))

(defun fpart-open (fo g)
  (flet ((o (ext) (eita.state.snapshot::make-out (format nil "~Apart-~D.~A" (fout-tmp fo) g ext))))
    (setf (aref (fout-parts fo) g) (%make-fpart :frt (o "frt") :dir (o "dir") :roots (o "roots")))))

(defun out-pad (o align)
  (let ((pos (eita.state.snapshot::out-bytes-total o)))
    (eita.state.snapshot::out-octets o (make-array (- (* align (ceiling pos align)) pos) :element-type '(unsigned-byte 8) :initial-element 0))))

(defun fpart-contract (fp haddr root n d level)
  "An account's storage, N slots, root ROOT: its roots.dat record and, with a frontier LEVEL
   at depth D whose levels give ROOT, its region (storage.frt) and storage.dir record."
  (eita.state.snapshot::out-octets (fpart-roots fp) haddr)
  (eita.state.snapshot::out-octets (fpart-roots fp) root)
  (incf (fpart-roots-n fp))
  (incf (aref (fpart-idx fp) (ldb (byte 16 4) (eita.state.snapshot:octets->int haddr 0 3))))
  (when (and (plusp d) (>= n +region-min+))
    (multiple-value-bind (levels r) (frontier-levels level)
      (if (not (equalp r root))
          (incf (fpart-whole fp))
          (let ((f (fpart-frt fp)) (rec (make-array 64 :element-type '(unsigned-byte 8) :initial-element 0)))
            (out-pad f (if (> d 1) 4096 512))
            (replace rec haddr)
            (setf (aref rec 32) d)
            (eita.state.snapshot::put-be rec 40 n 8)
            (eita.state.snapshot::put-be rec 48 (eita.state.snapshot::out-bytes-total f) 8) ; the part's; the join adds its start
            (dolist (l levels) (eita.state.snapshot::out-octets f l))
            (eita.state.snapshot::out-octets (fpart-dir fp) rec)
            (incf (fpart-regions fp)) (incf (aref (fpart-by-depth fp) d)))))))

(defun fpart-close (fp)
  (out-pad (fpart-frt fp) 4096)                 ; the joined regions keep their alignment
  (dolist (o (list (fpart-frt fp) (fpart-dir fp) (fpart-roots fp))) (eita.state.snapshot::out-close o 0 0 0 0 0 0)))

(defun join-parts (o paths &optional (fix (lambda (buf n g) (declare (ignore buf n g)))))
  "Append the data of the part files PATHS to O in order, deleting them; (FIX buf n g) may
   rewrite part G's bytes first."
  (let ((buf (make-array eita.state.snapshot::+wbuf+ :element-type '(unsigned-byte 8))))
    (loop for p in paths for g from 0
          do (with-open-file (in p :element-type '(unsigned-byte 8))
               (file-position in eita.state.snapshot::+header+)
               (loop for n = (read-sequence buf in) while (plusp n)
                     do (funcall fix buf n g)
                        (eita.state.snapshot::out-octets o (if (= n (length buf)) buf (subseq buf 0 n)))))
             (delete-file p))))

(defun frontier-finish (fo root manifest na ns)
  "Check the account levels against ROOT, join the parts, write the files and the manifest,
   publish FO's directory (tmp, then rename) and keep the two newest frontiers beside it.
   Prints what it wrote."
  (let* ((t0 (get-internal-real-time)) (tmp (fout-tmp fo)) (d (fout-d fo))
         (cid (getf manifest :chain-id)) (blk (getf manifest :block))
         (parts (loop for g below 16 collect (or (aref (fout-parts fo) g) (let ((fp (fpart-open fo g))) (fpart-close fp) fp))))
         (files '()))
    (flet ((out (name) (eita.state.snapshot::make-out (concatenate 'string tmp name)))
           (close-as (name o table count recsize)
             (push (list* name (eita.state.snapshot::out-close o table count recsize 0 cid blk)) files)
             (second (first files)))
           (paths (ext) (loop for g below 16 collect (format nil "~Apart-~D.~A" tmp g ext)))
           (sum (f) (reduce #'+ parts :key f)))
      (multiple-value-bind (levels r) (frontier-levels (fout-level fo))
        (unless (equalp r root) (error "the account levels at depth ~D do not give the root" d))
        (let ((o (out "accounts.frt")))
          (dolist (l levels) (eita.state.snapshot::out-octets o l))
          (close-as "accounts.frt" o 9 (/ (reduce #'+ levels :key #'length) 32) 32)))
      (let* ((sizes (mapcar (lambda (p) (with-open-file (s p :element-type '(unsigned-byte 8)) (- (file-length s) eita.state.snapshot::+header+)))
                            (paths "frt")))
             (starts (loop with at = eita.state.snapshot::+header+ for s in sizes collect at do (incf at s)))
             (o (out "storage.frt")))
        (join-parts o (paths "frt"))
        (close-as "storage.frt" o 10 (sum #'fpart-regions) 0)
        (setf o (out "storage.dir"))
        (join-parts o (paths "dir")
                    (lambda (buf n g)
                      (loop for i from 48 below n by 64
                            do (eita.state.snapshot::put-be buf i (+ (nth g starts) (eita.state.snapshot:octets->int buf i (+ i 8))) 8))))
        (close-as "storage.dir" o 11 (sum #'fpart-regions) 64))
      (let ((o (out "roots.dat")))
        (join-parts o (paths "roots"))
        (close-as "roots.dat" o 12 (sum #'fpart-roots-n) 64))
      (let ((o (out "roots.idx")) (at 0))
        (dolist (fp parts) (loop for c across (fpart-idx fp) do (eita.state.snapshot::out-int o at 4) (incf at c)))
        (close-as "roots.idx" o 13 (ash 1 20) 4))
      (eita.state.snapshot::finish-manifest
       tmp (list :version 2 :kind :frontier :chain-id cid :block blk :state-root (getf manifest :state-root)
                 :t 32 :hysteresis 0.75 :account-depth d)
       (list :accounts na :storage ns :regions (sum #'fpart-regions) :roots (sum #'fpart-roots-n))
       files "eita check-root")
      (let ((parent (subseq (fout-final fo) 0 (1+ (position #\/ (fout-final fo) :end (1- (length (fout-final fo))) :from-end t)))))
        (eita.state.snapshot:snap-publish parent blk tmp :final (fout-final fo))
        (dolist (old (nthcdr 2 (sort (mapcar (lambda (p) (cons (parse-integer (subseq (car (last (pathname-directory p))) 9) :junk-allowed t) p))
                                             (directory (concatenate 'string parent "frontier-*/")))
                                     #'> :key (lambda (c) (or (car c) -1)))))
          (sb-ext:run-program "rm" (list "-rf" (string-right-trim "/" (namestring (cdr old)))) :search t)))
      (format t "frontier: ~A published in ~,1F s: account depth ~D; ~{~A ~D bytes~^, ~}; ~D roots, ~D regions (by depth 1..6: ~{~D~^ ~}), ~D tries of ~D+ leaves rebuilt whole (not dense)~%"
              (fout-final fo) (/ (- (get-internal-real-time) t0) internal-time-units-per-second) d
              (loop for f in (reverse files) append (list (first f) (second f)))
              (sum #'fpart-roots-n) (sum #'fpart-regions)
              (loop for k from 1 to 6 collect (sum (lambda (fp) (aref (fpart-by-depth fp) k))))
              (sum #'fpart-whole) +region-min+)
      (format t "frontier: ~D bytes in all~%" (reduce #'+ files :key #'second)))))

(defun frontier-read (dir)
  "Read the frontier at DIR back and check it (the resume self-check, §10): every stored level
   is the one hashed from the level below, every region gives its roots.dat root, roots.idx
   indexes roots.dat, and the account levels give the manifest's :state-root. Returns
   (values root-bytes manifest): the state root with no change applied."
  (let* ((dir (namestring (eita.state.snapshot::as-dir dir)))
         (m (or (eita.state.snapshot:snap-sealed-p dir) (error "frontier ~A is not complete" dir)))
         (maps (mapcar (lambda (f) (cons f (eita.state.snapshot::map-file (concatenate 'string dir f))))
                       '("accounts.frt" "storage.frt" "storage.dir" "roots.dat" "roots.idx"))))
    (labels ((sap (f) (eita.state.snapshot:mapping-sap (cdr (assoc f maps :test #'string=))))
             (len (f) (- (eita.state.snapshot::mapping-len (cdr (assoc f maps :test #'string=))) eita.state.snapshot::+header+))
             (octs (f off n) (copy-sap (sap f) (+ eita.state.snapshot::+header+ off) n (make-array n :element-type '(unsigned-byte 8))))
             (int (f off n) (eita.state.snapshot:sap-be (sap f) (+ eita.state.snapshot::+header+ off) n))
             (levels-root (f off d)
               (multiple-value-bind (levels root) (frontier-levels (octs f off (* 32 (expt 16 d))))
                 (dolist (l levels root)
                   (unless (equalp l (octs f off (length l))) (error "frontier ~A: ~A at ~D: a stored level is not hashed from the one below" dir f off))
                   (incf off (length l))))))
      (unwind-protect
           (let ((root (levels-root "accounts.frt" 0 (getf m :account-depth)))
                 (idx (make-array (ash 1 20) :initial-element 0)) (j 0))
             (unless (string-equal (eita.mpt:bytes->hex root) (manifest-root m))
               (error "frontier ~A: the account levels give ~A, not the anchor's root" dir (eita.mpt:bytes->hex root)))
             (loop for r from 0 below (len "storage.dir") by 64
                   do (let ((haddr (octs "storage.dir" r 32)))
                        (loop while (and (< j (len "roots.dat")) (plusp (eita.state.snapshot::cmp-key haddr (sap "roots.dat") (+ eita.state.snapshot::+header+ j) 32)))
                              do (incf j 64))
                        (unless (and (< j (len "roots.dat")) (equalp haddr (octs "roots.dat" j 32))
                                     (equalp (octs "roots.dat" (+ j 32) 32)
                                             (levels-root "storage.frt" (- (int "storage.dir" (+ r 48) 8) eita.state.snapshot::+header+)
                                                          (int "storage.dir" (+ r 32) 1))))
                          (error "frontier ~A: the region of ~A does not give its roots.dat root" dir (eita.mpt:bytes->hex haddr)))))
             (loop for r from 0 below (len "roots.dat") by 64 do (incf (aref idx (ash (int "roots.dat" r 3) -4))))
             (loop with at = 0 for q below (ash 1 20)
                   do (unless (= at (int "roots.idx" (* 4 q) 4)) (error "frontier ~A: roots.idx[~D] is wrong" dir q))
                      (incf at (aref idx q)))
             (values root m))
        (mapc (lambda (c) (eita.state.snapshot::unmap (cdr c))) maps)))))

;;; ------------------------------------------------------------ the pass over a stack
;;;
;;; A stack is the trie's own order: accounts.dat by keccak(addr), storage.dat by
;;; (keccak(addr), keccak(slot)), each account's slots one run right where its record sits.
;;; So nothing is hashed, sorted or partitioned: each of the 16 top-nibble groups of the
;;; key space goes through `compose-accounts-2` (the base and the layers composed, as major
;;; compaction composes them) into two stack tries, an account's storage trie first, then
;;; its leaf in the account trie, and SPLIT-ROOT combines the groups. Memory per thread: the
;;; two tries' 64 frames; the base's mapped pages are released behind the scan.

(defun snapshot-root-2 (s ls threads &optional fo)
  "(values root-bytes n-accounts n-slots) of the base S under the layers LS (newest
   first): the state the stack reads as (Lean `view`, S1 applied). FO (`make-fout`): the
   pass also writes the frontier's parts and its account level."
  (let ((na 0) (ns 0) (lock (sb-thread:make-mutex)))
    (eita.state.snapshot:advise-sequential (eita.state.snapshot:snap-acct s))   ; each range is a scan
    (eita.state.snapshot:advise-sequential (eita.state.snapshot:snap-slot-map s))
    (flet ((feed (st g w)
             (declare (ignore w))
             (let ((sst (make-stack-trie 0)) (key (make-array 32 :element-type '(unsigned-byte 8))) (a 0) (n 0)
                   (fp (and fo (fpart-open fo g))) (sd 0) (slevel nil))
               (declare (type fixnum a n sd))
               (when fo
                 (setf (st-cap st) (1- (fout-d fo)) (st-capture st) (frontier-capture (fout-level fo) (fout-d fo))))
               (multiple-value-bind (lo hi) (eita.state.snapshot::key-range g 4 32)
                 (eita.state.snapshot:compose-accounts-2
                  ls s lo hi
                  (lambda (sap off)
                    (copy-sap sap (+ off 32) 32 key)
                    (st-push sst key 0 (eita.mpt:rlp-encode (eita.mpt:rlp-bytes (minimal-be sap (+ off 64) 32))))
                    (incf n))
                  (lambda (sap off nslots wiped)
                    (declare (ignore wiped))
                    (let ((nonce (minimal-be sap (+ off 56) 8)) (balance (minimal-be sap (+ off 64) 32))
                          (codehash (copy-sap sap (+ off 96) 32 (make-array 32 :element-type '(unsigned-byte 8)))))
                      (when (eita.state.snapshot::s1-included-p
                             (eita.state.snapshot::sap-be sap (+ off 56) 8) (eita.state.snapshot::sap-be sap (+ off 64) 32)
                             (eita.state.snapshot::sap-be sap (+ off 96) 32) (plusp nslots)
                             (logtest 1 (eita.state.snapshot::sap-be sap (+ off 52) 4)))
                        (copy-sap sap off 32 key)
                        (let ((sroot (st-root-bytes (st-finish sst))))
                          (st-push st key 0 (eita.mpt:account-leaf-value nonce balance sroot codehash))
                          (when (and fp (plusp nslots)) (fpart-contract fp key sroot nslots sd slevel)))
                        (incf a))
                      (st-reset sst 0)))
                  :release t
                  :slots-fn (and fp (lambda (m)   ; the storage trie's frontier depth, from its records' count
                                      (setf sd (frontier-depth m) (st-cap sst) (1- sd)
                                            slevel (and (plusp sd) (make-array (* 32 (expt 16 sd)) :element-type '(unsigned-byte 8) :initial-element 0)))
                                      (when slevel (setf (st-capture sst) (frontier-capture slevel sd)))))))
               (when fp (fpart-close fp))
               (sb-thread:with-mutex (lock) (incf na a) (incf ns n)))))
      (values (st-root-bytes (split-root 16 (lambda (g)
                                                  (multiple-value-bind (lo hi) (eita.state.snapshot::key-range g 4 32)
                                                    (some (lambda (x) (let ((r (eita.state.snapshot:snap-run x :accounts lo hi)))
                                                                        (< (eita.state.snapshot::run-i r) (eita.state.snapshot::run-j r))))
                                                          (cons s ls))))
                                             #'feed threads))
              na ns))))

;;; ------------------------------------------------------------ the state root

(defun manifest-root (m)
  "The :state-root of the manifest M, lower-case hex without 0x, or NIL."
  (let ((r (getf m :state-root)))
    (and r (string-downcase (if (and (> (length r) 1) (string-equal "0x" r :end2 2)) (subseq r 2) r)))))

(defun snapshot-root (dir &key (threads (eita.state.snapshot:hardware-threads)) layers frontier)
  "(values root-hex expected-hex n-accounts n-slots) for the snapshot at DIR, or with
   LAYERS (layer directories, oldest first) for the state of that stack over it (Lean
   `view`): no merged snapshot is written. Signals when a fence misplaces a sampled record
   (`verify-fences`: the pass reads the base in order, the replay through its fences).
   FRONTIER (a directory, frontier-N/): the same pass writes the stack's frontier there,
   published only when the root matches; a failure to write it changes no verdict."
  (let* ((s (eita.state.snapshot:snap-open dir))
         (ls (reverse (mapcar #'eita.state.snapshot:snap-open layers)))   ; newest first
         (fo (and frontier (make-fout frontier (cons s ls)))))
    (unwind-protect
         (multiple-value-bind (root na ns) (progn (mapc #'eita.state.snapshot:verify-fences (cons s ls))
                                                  (snapshot-root-2 s ls (max 1 threads) fo))
           (unless (or ls (= ns (eita.state.snapshot:snap-n-slots s)))
             (error "~A: ~D storage records seen, manifest says ~D" dir ns (eita.state.snapshot:snap-n-slots s)))
           (let* ((m (eita.state.snapshot:snap-manifest (or (first ls) s))) (expected (manifest-root m)))
             (when (and fo expected (string-equal expected (eita.mpt:bytes->hex root)))
               (handler-case (frontier-finish fo root m na ns)
                 (error (e) (format t "frontier: not written: ~A~%" e))))
             (values (eita.mpt:bytes->hex root) expected na ns)))
      (when fo (sb-ext:run-program "rm" (list "-rf" (fout-tmp fo)) :search t))
      (mapc #'eita.state.snapshot:snap-close ls)
      (eita.state.snapshot:snap-close s))))

(defun exit-with-parent (pid)
  "A checker the replay spawned (--parent PID) lives only as long as the replay: once its
   parent is gone (it is reparented) it exits within a second, releasing its heap and
   threads. Portable (Linux and macOS): polls getppid."
  (sb-thread:make-thread
   (lambda () (loop (unless (= (sb-posix:getppid) pid) (sb-ext:exit :code 3 :abort t)) (sleep 1)))
   :name "parent watch"))

(defun main (args)
  (let* ((opts (loop for o in '("--parent" "--emit-frontier")
                     collect (let ((p (position o args :test #'string=)))
                               (when p (prog1 (nth (1+ p) args) (setf args (append (subseq args 0 p) (nthcdr (+ p 2) args))))))))
         (frontier (second opts))
         (dir (progn (when (first opts) (exit-with-parent (parse-integer (first opts)))) (first args)))
         (threads (find-if (lambda (a) (every #'digit-char-p a)) (rest args)))
         (layers (remove threads (rest args))))
    (unless dir (format t "usage: eita check-root [--parent PID] [--emit-frontier DIR] <snap-dir> [<layer-dir> ...] [threads]~%") (sb-ext:quit :unix-status 2))
    (multiple-value-bind (root expected na ns)
        (apply #'snapshot-root dir :layers layers :frontier frontier (and threads (list :threads (parse-integer threads))))
      (format t "~&parsed ~D accounts, ~D slots (snapshot)~%" na ns)
      (format t "~&CL trie root : ~A~%" root)
      (when expected (format t "snapshot root: ~A~%" expected))
      (if (and expected (string-equal root expected))
          (progn (format t "MATCH~%") (sb-ext:quit :unix-status 0))
          (progn (format t "~A~%" (if expected "MISMATCH" "(no state root to compare)"))
                 (sb-ext:quit :unix-status 1))))))

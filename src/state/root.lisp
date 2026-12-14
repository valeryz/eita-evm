;;;; state/root.lisp — the state root of a binary snapshot stack (snap-N/ and its layers),
;;;; streaming.
;;;;
;;;;   eita check-root [--parent PID] [--emit-frontier DIR] [--from FRONTIER [--shadow]]
;;;;                   <snap-dir> [<layer-dir> ...] [threads]
;;;;
;;;; Prints `CL trie root : <hex>` and MATCH / MISMATCH against the manifest's
;;;; :state-root (the header root it was written for); root-check-finish! reads the root
;;;; line. Exit 0 on MATCH. THREADS defaults to the hardware thread count. --parent PID
;;;; (the replay's spawn): exit as soon as process PID is no longer the parent. --emit-frontier
;;;; DIR: the pass writes the stack's frontier (frontier-N/), published on MATCH only.
;;;; --from FRONTIER (a verified anchor's frontier-A/): the incremental pass (below), which
;;;; decides on a MATCH; otherwise, or with --shadow, the full pass runs too and decides.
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

;;; ------------------------------------------------------------ leaves from records

(defun push-slot (st key sap off)
  "Push the storage record at SAP+OFF (hslot, value) into the stack trie ST; KEY: scratch."
  (copy-sap sap (+ off 32) 32 key)
  (st-push st key 0 (eita.mpt:rlp-encode (eita.mpt:rlp-bytes (minimal-be sap (+ off 64) 32)))))

(defun push-account (st key sap off sroot)
  "The account record at SAP+OFF, whose storage root is SROOT: when S1 includes it (Lean
   `mat`: non-empty, storage, or the existence mark), push its leaf into the stack trie ST and
   return true. KEY: scratch; it holds the account's hkey after."
  (copy-sap sap off 32 key)
  (when (eita.state.snapshot::s1-included-p
         (eita.state.snapshot::sap-be sap (+ off 56) 8) (eita.state.snapshot::sap-be sap (+ off 64) 32)
         (eita.state.snapshot::sap-be sap (+ off 96) 32) (not (equalp sroot (eita.mpt:empty-root-bytes)))
         (logtest 1 (eita.state.snapshot::sap-be sap (+ off 52) 4)))
    (st-push st key 0 (eita.mpt:account-leaf-value (minimal-be sap (+ off 56) 8) (minimal-be sap (+ off 64) 32) sroot
                                                   (copy-sap sap (+ off 96) 32 (make-array 32 :element-type '(unsigned-byte 8)))))
    t))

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

(defun branch-node (refs)
  "The branch node over the 16 references REFS (NIL: none)."
  (eita.mpt:rlp-list* (nconc (mapcar (lambda (r) (or r *empty-item*)) refs) (list *empty-item*))))

(defun branch-item (ref start)
  "The branch node over the references (REF i), i in [START, START+16) (NIL: none)."
  (branch-node (loop for i from start below (+ start 16) collect (funcall ref i))))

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

(defun storage-capture (sst n)
  "Set the storage trie SST up to capture its frontier, at the depth of N leaves (an upper
   bound of its count). (values depth level): LEVEL NIL for no frontier."
  (let* ((sd (frontier-depth n))
         (slevel (and (plusp sd) (make-array (* 32 (expt 16 sd)) :element-type '(unsigned-byte 8) :initial-element 0))))
    (setf (st-cap sst) (1- sd))
    (when slevel (setf (st-capture sst) (frontier-capture slevel sd)))
    (values sd slevel)))

(defun ref-at (level i)
  (let ((o (* 32 i)))
    (and (find-if-not #'zerop level :start o :end (+ o 32)) (eita.mpt:rlp-bytes (subseq level o (+ o 32))))))

(defun frontier-levels (level)
  "(values levels root-bytes dense): the frontier LEVEL (depth d) and the levels d-1..1 hashed
   from it, bottom first (Lean `refAt`), the root: the branch over level 1 (Lean `assemble`;
   emptyRoot when LEVEL is all zero), and Lean `DenseAbove d` read off the levels: no prefix
   above the frontier, the root's included, has exactly one non-empty child."
  (let ((levels (list level)) (dense t))
    (flet ((branch-hash (v q)          ; the reference over entries 16q..16q+15 of V, NIL if none
             (let* ((refs (loop for i from (* 16 q) below (* 16 (1+ q)) collect (ref-at v i)))
                    (c (count-if #'identity refs)))
               (when (= c 1) (setf dense nil))
               (and (plusp c) (eita.mpt:%keccak (eita.mpt:rlp-encode (branch-node refs)))))))
      (loop while (> (length (first levels)) 512)
            do (let* ((v (first levels)) (up (make-array (floor (length v) 16) :element-type '(unsigned-byte 8) :initial-element 0)))
                 (dotimes (q (floor (length v) 512))
                   (let ((h (branch-hash v q))) (when h (replace up h :start1 (* 32 q)))))
                 (push up levels)))
      (let ((root (or (branch-hash (first levels) 0) (eita.mpt:empty-root-bytes))))
        (values (reverse levels) root dense)))))

(defstruct (fout (:constructor %make-fout)) tmp final d level levels (parts (make-array 16 :initial-element nil)))
(defstruct (fpart (:constructor %make-fpart))
  frt dir roots (idx (make-array 65536 :element-type '(unsigned-byte 32) :initial-element 0))
  (regions 0) (roots-n 0) (whole 0) (by-depth (make-array 7 :initial-element 0)))

(defun make-fout (final srcs &key levels)
  "The frontier the pass over SRCS writes, to be published as FINAL; NIL (said) when the
   account trie is too small to have one at depth 2 or more. LEVELS: the account levels,
   already hashed (the incremental pass's), which fix the depth."
  (let* ((n (reduce #'+ srcs :key #'eita.state.snapshot:snap-n-accounts))
         (d (if levels (length levels) (frontier-depth n)))
         (f (string-right-trim "/" (namestring final))) (p (1+ (or (position #\/ f :from-end t) -1)))
         (tmp (format nil "~A.tmp-~A/" (subseq f 0 p) (subseq f p))))
    (if (< d 2)
        (progn (format t "frontier: none (~D accounts: rebuilt whole)~%" n) nil)
        (progn (sb-ext:run-program "rm" (list "-rf" tmp) :search t)
               (ensure-directories-exist tmp)
               (%make-fout :tmp tmp :final (format nil "~A/" f) :d d :levels levels
                           :level (or (first levels) (make-array (* 32 (expt 16 d)) :element-type '(unsigned-byte 8) :initial-element 0)))))))

(defun fpart-open (fo g)
  (flet ((o (ext) (eita.state.snapshot::make-out (format nil "~Apart-~D.~A" (fout-tmp fo) g ext))))
    (setf (aref (fout-parts fo) g) (%make-fpart :frt (o "frt") :dir (o "dir") :roots (o "roots")))))

(defun out-pad (o align)
  (let ((pos (eita.state.snapshot::out-bytes-total o)))
    (eita.state.snapshot::out-octets o (make-array (- (* align (ceiling pos align)) pos) :element-type '(unsigned-byte 8) :initial-element 0))))

(defun fpart-root (fp haddr root)
  "An account's roots.dat record: its storage root ROOT."
  (eita.state.snapshot::out-octets (fpart-roots fp) haddr)
  (eita.state.snapshot::out-octets (fpart-roots fp) root)
  (incf (fpart-roots-n fp))
  (incf (aref (fpart-idx fp) (ldb (byte 16 4) (eita.state.snapshot:octets->int haddr 0 3)))))

(defun fpart-region (fp haddr d n write)
  "An account's region at depth D (N slots): its storage.dir record, and (WRITE out) writes
   its levels to storage.frt."
  (let ((f (fpart-frt fp)) (rec (make-array 64 :element-type '(unsigned-byte 8) :initial-element 0)))
    (out-pad f (if (> d 1) 4096 512))
    (replace rec haddr)
    (setf (aref rec 32) d)
    (eita.state.snapshot::put-be rec 40 n 8)
    (eita.state.snapshot::put-be rec 48 (eita.state.snapshot::out-bytes-total f) 8) ; the part's; the join adds its start
    (funcall write f)
    (eita.state.snapshot::out-octets (fpart-dir fp) rec)
    (incf (fpart-regions fp)) (incf (aref (fpart-by-depth fp) d))))

(defun fpart-contract (fp haddr root n d level)
  "An account's storage, N slots, root ROOT: its roots.dat record and, with a frontier LEVEL
   at depth D whose levels give ROOT, its region (storage.frt) and storage.dir record."
  (fpart-root fp haddr root)
  (when (and (plusp d) (>= n +region-min+))
    (let ((levels (region-levels level root)))
      (if levels
          (fpart-region fp haddr d n (lambda (f) (dolist (l levels) (eita.state.snapshot::out-octets f l))))
          (incf (fpart-whole fp))))))

(defun region-levels (level root)
  "The levels hashed from a captured frontier LEVEL when they give ROOT (the trie's own,
   from its stack build: then the capture was its frontier), else NIL: no region."
  (multiple-value-bind (levels r) (frontier-levels level)
    (and (equalp r root) levels)))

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

(defun frontier-finish (fo root manifest na ns composition &key (publish t))
  "Check the account levels against ROOT, join the parts, write the files and the manifest
   (with COMPOSITION, the stack's: what an incremental pass from it checks), publish FO's
   directory (tmp, then rename) and keep the two newest frontiers beside it; with PUBLISH NIL
   leave it in its tmp directory. Prints what it wrote; returns the manifest."
  (let* ((t0 (get-internal-real-time)) (tmp (fout-tmp fo)) (d (fout-d fo))
         (cid (getf manifest :chain-id)) (blk (getf manifest :block))
         (parts (loop for g below 16 collect (or (aref (fout-parts fo) g) (let ((fp (fpart-open fo g))) (fpart-close fp) fp))))
         (files '()) (written nil))
    (flet ((out (name) (eita.state.snapshot::make-out (concatenate 'string tmp name)))
           (close-as (name o table count recsize)
             (push (list* name (eita.state.snapshot::out-close o table count recsize 0 cid blk)) files)
             (second (first files)))
           (paths (ext) (loop for g below 16 collect (format nil "~Apart-~D.~A" tmp g ext)))
           (sum (f) (reduce #'+ parts :key f)))
      (multiple-value-bind (levels r) (if (fout-levels fo) (values (fout-levels fo) root) (frontier-levels (fout-level fo)))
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
      (setf written
            (eita.state.snapshot::finish-manifest
             tmp (list :version 2 :kind :frontier :chain-id cid :block blk :state-root (getf manifest :state-root)
                       :t 32 :hysteresis 0.75 :account-depth d :composition composition)
             (list :accounts na :storage ns :regions (sum #'fpart-regions) :roots (sum #'fpart-roots-n))
             files "eita check-root"))
      (when publish
        (let ((parent (subseq (fout-final fo) 0 (1+ (position #\/ (fout-final fo) :end (1- (length (fout-final fo))) :from-end t)))))
          (eita.state.snapshot:snap-publish parent blk tmp :final (fout-final fo))
          (dolist (old (nthcdr 2 (sort (mapcar (lambda (p) (cons (parse-integer (subseq (car (last (pathname-directory p))) 9) :junk-allowed t) p))
                                               (directory (concatenate 'string parent "frontier-*/")))
                                       #'> :key (lambda (c) (or (car c) -1)))))
            (sb-ext:run-program "rm" (list "-rf" (string-right-trim "/" (namestring (cdr old)))) :search t))))
      (format t "frontier: ~A ~:[written~;published~] in ~,1F s: account depth ~D; ~{~A ~D bytes~^, ~}; ~D roots, ~D regions (by depth 1..6: ~{~D~^ ~}), ~D tries of ~D+ leaves rebuilt whole (not dense)~%"
              (if publish (fout-final fo) tmp) publish (/ (- (get-internal-real-time) t0) internal-time-units-per-second) d
              (loop for f in (reverse files) append (list (first f) (second f)))
              (sum #'fpart-roots-n) (sum #'fpart-regions)
              (loop for k from 1 to 6 collect (sum (lambda (fp) (aref (fpart-by-depth fp) k))))
              (sum #'fpart-whole) +region-min+)
      (format t "frontier: ~D bytes in all~%" (reduce #'+ files :key #'second))
      written)))

(defstruct (frontier (:constructor %make-frontier) (:conc-name fr-)) dir manifest maps)

(defun frontier-open (dir)
  "Map the frontier at DIR (sealed: complete, every file its size)."
  (let* ((dir (namestring (eita.state.snapshot::as-dir dir)))
         (m (or (eita.state.snapshot:snap-sealed-p dir) (error "frontier ~A is not complete" dir))))
    (%make-frontier :dir dir :manifest m
                    :maps (mapcar (lambda (f) (cons f (eita.state.snapshot::map-file (concatenate 'string dir f))))
                                  '("accounts.frt" "storage.frt" "storage.dir" "roots.dat" "roots.idx")))))

(defun frontier-close (fr) (mapc (lambda (c) (eita.state.snapshot::unmap (cdr c))) (fr-maps fr)))
(defun fr-map (fr f) (cdr (assoc f (fr-maps fr) :test #'string=)))
(defun fr-sap (fr f) (eita.state.snapshot:mapping-sap (fr-map fr f)))
(defun fr-len (fr f) (- (eita.state.snapshot::mapping-len (fr-map fr f)) eita.state.snapshot::+header+))
(defun fr-octs (fr f off n) (copy-sap (fr-sap fr f) (+ eita.state.snapshot::+header+ off) n (make-array n :element-type '(unsigned-byte 8))))
(defun fr-int (fr f off n) (eita.state.snapshot:sap-be (fr-sap fr f) (+ eita.state.snapshot::+header+ off) n))

(defun fr-search (fr f key lo hi)
  "The data offset of the 64-byte record of F (sorted by its 32-byte key) whose key is KEY,
   among the records [LO, HI); NIL."
  (let ((sap (fr-sap fr f)))
    (loop while (< lo hi)
          do (let* ((m (floor (+ lo hi) 2)) (c (eita.state.snapshot::cmp-key key sap (+ eita.state.snapshot::+header+ (* 64 m)) 32)))
               (cond ((zerop c) (return (* 64 m))) ((plusp c) (setf lo (1+ m))) (t (setf hi m)))))))

(defun fr-root (fr haddr)
  "The roots.dat storage root of the account HADDR (through roots.idx), or NIL: no storage."
  (let* ((q (ash (eita.state.snapshot:octets->int haddr 0 3) -4))
         (lo (fr-int fr "roots.idx" (* 4 q) 4))
         (hi (if (< q (1- (ash 1 20))) (fr-int fr "roots.idx" (* 4 (1+ q)) 4) (floor (fr-len fr "roots.dat") 64)))
         (o (fr-search fr "roots.dat" haddr lo hi)))
    (and o (fr-octs fr "roots.dat" (+ o 32) 32))))

(defun fr-region (fr haddr)
  "(values d n offset) of HADDR's region (OFFSET: in storage.frt's data), or NIL: none."
  (let ((o (fr-search fr "storage.dir" haddr 0 (floor (fr-len fr "storage.dir") 64))))
    (and o (values (fr-int fr "storage.dir" (+ o 32) 1) (fr-int fr "storage.dir" (+ o 40) 8)
                   (- (fr-int fr "storage.dir" (+ o 48) 8) eita.state.snapshot::+header+)))))

(defun region-bytes (d) (* 32 (loop for k from 1 to d sum (expt 16 k))))

(defun frontier-read (dir)
  "Read the frontier at DIR back and check it (the resume self-check, §10): every stored level
   is the one hashed from the level below, every region gives its roots.dat root, roots.idx
   indexes roots.dat, and the account levels give the manifest's :state-root. Returns
   (values root-bytes manifest): the state root with no change applied."
  (let* ((fr (frontier-open dir)) (dir (fr-dir fr)) (m (fr-manifest fr)))
    (labels ((sap (f) (fr-sap fr f))
             (len (f) (fr-len fr f))
             (octs (f off n) (fr-octs fr f off n))
             (int (f off n) (fr-int fr f off n))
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
        (frontier-close fr)))))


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
                  (lambda (sap off) (push-slot sst key sap off) (incf n))
                  (lambda (sap off nslots wiped)
                    (declare (ignore wiped))
                    (let ((sroot (st-root-bytes (st-finish sst))))
                      (when (push-account st key sap off sroot)
                        (when (and fp (plusp nslots)) (fpart-contract fp key sroot nslots sd slevel))
                        (incf a)))
                    (st-reset sst 0))
                  :release t
                  :slots-fn (and fp (lambda (m) (setf (values sd slevel) (storage-capture sst m))))))
               (when fp (fpart-close fp))
               (sb-thread:with-mutex (lock) (incf na a) (incf ns n)))))
      (values (st-root-bytes (split-root 16 (lambda (g)
                                                  (multiple-value-bind (lo hi) (eita.state.snapshot::key-range g 4 32)
                                                    (some (lambda (x) (let ((r (eita.state.snapshot:snap-run x :accounts lo hi)))
                                                                        (< (eita.state.snapshot::run-i r) (eita.state.snapshot::run-j r))))
                                                          (cons s ls))))
                                             #'feed threads))
              na ns))))

;;; ------------------------------------------------------------ the incremental pass
;;;
;;; Lean `Frontier.Worker.stepBy` / `layered_root_stepBy`, over files. From frontier-A/ (a
;;; verified anchor's, which names its stack's composition) and the stack at N: the layers of
;;; the stack that A's composition lacks are the dirty set (Lean
;;; `Persist.Layered.applyAll_untouched_acct`/`_slot`: a key none of them holds reads as at A;
;;; a minor compaction's layer holds every key of the layers it composed). Only their
;;; buckets are rebuilt, each a stack trie over `compose-range` of its key range in the whole
;;; stack, as the full pass builds it:
;;;   1. dirty: the new layers' accounts by bucket (top D nibbles), their slots by bucket of
;;;      their contract's region (top d_c nibbles); a contract with no region, or WIPED in a
;;;      new layer, is rebuilt whole (and gets a region past +region-min+ records);
;;;   2. storage, contracts in parallel: the dirty buckets into a copy of the region's level,
;;;      the levels above hashed from it (`frontier-levels`, DenseAbove checked, else whole);
;;;   3. accounts, dirty buckets in parallel, the leaves carrying the new storage roots, else
;;;      roots.dat's; every reference a 32-byte hash (else the full pass);
;;;   4. the account levels hashed from level D (DenseAbove checked, else the full pass).
;;; A wrong frontier entry can only give a wrong root: the header root is the check.

(defstruct (dc (:constructor make-dc (haddr)))   ; a contract whose storage the new layers touch
  haddr wiped (d 0) (n 0) off buckets root levels)

(defstruct (istep (:constructor make-istep)) fr levels contracts stats)

(defun new-layers (fr s ls)
  "The layers of the stack S, LS (newest first) that frontier FR's composition lacks (newest
   first), once the stack is checked to extend that composition: the same base, the layers
   contiguous, every layer of the composition in the stack or inside the range of a new layer
   (a minor compaction's: it holds every key of the layers it composed; a layer re-executed
   over that range cannot be here, as a run drops the frontiers above its start block,
   `drop-stale-rootouts!`). Signals otherwise: the caller runs the full pass."
  (let* ((m (fr-manifest fr)) (a (getf m :block))
         (old (and (getf m :composition) (eita.state.snapshot:parse-composition (getf m :composition) a)))
         (comps (mapcar #'eita.state.snapshot:component-of (cons s (reverse ls)))))
    (unless old (error "frontier-~D names no composition (written before the incremental check)" a))
    (unless (equal (first old) (first comps)) (error "the base is not frontier-~D's (a major compaction since)" a))
    (loop for (x y) on comps while y
          do (unless (eql (second y) (if (eq (first x) :base) (second x) (third x)))
               (error "the stack is not contiguous at ~S" y)))
    (unless (> (third (car (last comps))) a) (error "the stack's top is not above block ~D" a))
    (let ((new (remove-if (lambda (l) (member (eita.state.snapshot:component-of l) old :test #'equal)) ls)))
      (dolist (c (rest old) new)
        (unless (or (member c comps :test #'equal)
                    (some (lambda (l) (let ((x (eita.state.snapshot:component-of l))) (and (<= (second x) (second c)) (>= (third x) (third c)))))
                          new))
          (error "layer ~S of frontier-~D's stack is neither in this stack nor composed into a new layer" c a))))))

(defun scan-dirty (fr new d)
  "(values bits contracts): the dirty account buckets (16^D bits) and, by hashed address (an
   integer), the contracts whose storage the NEW layers touch (WIPED, or slots: a region's
   dirty buckets). Reads the new layers' files once, in order."
  (let ((bits (make-array (expt 16 d) :element-type 'bit :initial-element 0)) (cs (make-hash-table)))
    (flet ((bucket (sap off k) (ash (eita.state.snapshot:sap-be sap off (ceiling k 2)) (if (oddp k) -4 0)))
           (contract (sap off)
             (let ((h (eita.state.snapshot:sap-be sap off 32)))
               (or (gethash h cs)
                   (setf (gethash h cs)
                         (let ((c (make-dc (copy-sap sap off 32 (make-array 32 :element-type '(unsigned-byte 8))))))
                           (multiple-value-bind (rd rn roff) (fr-region fr (dc-haddr c))
                             (when rd
                               (setf (dc-d c) rd (dc-n c) rn (dc-off c) roff
                                     (dc-buckets c) (make-array (expt 16 rd) :element-type 'bit :initial-element 0))))
                           c))))))
      (dolist (l new)
        (let ((sap (eita.state.snapshot:mapping-sap (eita.state.snapshot:snap-acct l))))
          (dotimes (i (eita.state.snapshot:snap-n-accounts l))
            (let ((off (+ eita.state.snapshot::+header+ (* i eita.state.snapshot::+acct-rec-2+))))
              (setf (sbit bits (bucket sap off d)) 1)
              (when (logtest eita.state.snapshot::+flag-wiped+ (eita.state.snapshot:sap-be sap (+ off 52) 4))
                (setf (dc-wiped (contract sap off)) t)))))
        (let ((sap (eita.state.snapshot:mapping-sap (eita.state.snapshot:snap-slot-map l))) (c nil) (prev 0))
          (dotimes (i (eita.state.snapshot:snap-n-slots l))
            (let ((off (+ eita.state.snapshot::+header+ (* i eita.state.snapshot::+slot-rec-2+))))
              (unless (and c (zerop (eita.state.snapshot::cmp-sap* sap off sap prev 32)))
                (setf c (contract sap off) (sbit bits (bucket sap off d)) 1))
              (setf prev off)
              (when (dc-buckets c) (setf (sbit (dc-buckets c) (bucket sap (+ off 32) (dc-d c))) 1)))))))
    (values bits cs)))

(defun mismatch-order (a b)
  "-1 / 0 / 1: the octet vectors A against B (of one length), as memcmp."
  (let ((i (mismatch a b))) (cond ((null i) 0) ((< (aref a i) (aref b i)) -1) (t 1))))

(defun set-ref (level i ref)
  "Entry I of LEVEL := REF (`frontier-subref`): zero for none; a 32-byte hash, else NIL (a
   reference that is not a hash cannot be a frontier entry)."
  (cond ((null ref) (fill level 0 :start (* 32 i) :end (* 32 (1+ i))) t)
        ((and (eq (car ref) :bytes) (= 32 (length (cdr ref)))) (replace level (cdr ref) :start1 (* 32 i)) t)))

(defun step-contract (c fr ls s st)
  "Contract C's storage trie at N (Lean `Trie1.root` of its step): its region's dirty buckets
   rebuilt into a copy of its level, or the whole trie (no region, WIPED, not dense). Sets
   C's root, and its levels when it has a region."
  (let ((srcs (eita.state.snapshot::slot-sources ls s (dc-haddr c)))
        (key (make-array 32 :element-type '(unsigned-byte 8))))
    (flet ((runs (lo hi) (mapcar (lambda (x) (eita.state.snapshot:snap-run (car x) :storage lo hi (cdr x))) srcs)))
      (when (and (dc-buckets c) (not (dc-wiped c)))
        (let* ((d (dc-d c)) (h (eita.state.snapshot:octets->int (dc-haddr c))) (ok t)
               (level (fr-octs fr "storage.frt" (dc-off c) (* 32 (expt 16 d)))))
          (setf (st-cap st) -1)
          (loop for q = (position 1 (dc-buckets c)) then (position 1 (dc-buckets c) :start (1+ q)) while q
                do (st-reset st d)
                   (multiple-value-bind (lo hi) (eita.state.snapshot::key-range (logior (ash h (* 4 d)) q) (+ 256 (* 4 d)) 64)
                     (eita.state.snapshot:compose-range (runs lo hi) (lambda (sap off) (push-slot st key sap off)) :drop-zero 64))
                   (unless (set-ref level q (frontier-subref st)) (setf ok nil)))
          (multiple-value-bind (levels root dense) (frontier-levels level)
            (when (and ok dense)
              (setf (dc-root c) root (dc-levels c) (and (find-if-not #'zerop level) levels))
              (return-from step-contract c)))))
      (multiple-value-bind (lo hi) (eita.state.snapshot::storage-range (dc-haddr c))
        (let* ((rs (runs lo hi)) (n (reduce #'+ rs :key (lambda (r) (- (eita.state.snapshot::run-j r) (eita.state.snapshot::run-i r))))))
          (st-reset st 0)
          (multiple-value-bind (sd slevel) (storage-capture st n)
            (eita.state.snapshot:compose-range rs (lambda (sap off) (push-slot st key sap off)) :drop-zero 64)
            (setf (dc-root c) (st-root-bytes (st-finish st)) (dc-d c) sd (dc-n c) n
                  (dc-levels c) (and slevel (region-levels slevel (dc-root c))))
            (setf (st-cap st) -1))))
      c)))

(defun incremental-root (s ls from threads)
  "(values root-bytes istep) of the stack S, LS (newest first) from the frontier FROM (a
   verified anchor's, below the stack's top): the incremental pass. ISTEP (its frontier, the
   new levels and storage, for `frontier-write-step`) holds FROM mapped: `frontier-close`
   it. Signals when the pass cannot apply (no composition, another base, not dense, a short
   reference): the caller runs the full pass."
  (let ((fr (frontier-open from)) (ok nil))
    (unwind-protect
         (let* ((d (getf (fr-manifest fr) :account-depth)) (new (new-layers fr s ls)))
           (multiple-value-bind (bits cs) (scan-dirty fr new d)
             (let* ((cv (sort (coerce (loop for c being the hash-values of cs collect c) 'simple-vector)
                              (lambda (a b) (minusp (mismatch-order a b))) :key #'dc-haddr))
                    (level (fr-octs fr "accounts.frt" 0 (* 32 (expt 16 d))))
                    (ps (coerce (loop for p below (length bits) when (= 1 (sbit bits p)) collect p) 'simple-vector))
                    (roots (make-hash-table)) (short nil))
               (run-pool threads (length cv) (lambda (i w) (step-contract (svref cv i) fr ls s (worker-trie w))))
               (loop for c across cv do (setf (gethash (eita.state.snapshot:octets->int (dc-haddr c)) roots) (dc-root c)))
               (run-pool threads (length ps)
                         (lambda (i w)
                           (let ((st (st-reset (worker-trie w) d)) (key (make-array 32 :element-type '(unsigned-byte 8))) (p (svref ps i)))
                             (setf (st-cap st) -1)
                             (multiple-value-bind (lo hi) (eita.state.snapshot::key-range p (* 4 d) 32)
                               (eita.state.snapshot:compose-range
                                (mapcar (lambda (x) (eita.state.snapshot:snap-run x :accounts lo hi)) (append ls (list s)))
                                (lambda (sap off)
                                  (let ((h (eita.state.snapshot:sap-be sap off 32)))
                                    (copy-sap sap off 32 key)
                                    (push-account st key sap off (or (gethash h roots) (fr-root fr key) (eita.mpt:empty-root-bytes)))))))
                             (unless (set-ref level p (frontier-subref st)) (setf short p)))))
               (when short (error "account bucket ~D's reference is not a 32-byte hash" short))
               (multiple-value-bind (levels root dense) (frontier-levels level)
                 (unless dense (error "the account trie is not dense above depth ~D" d))
                 (setf ok t)
                 (values root
                         (make-istep :fr fr :levels levels :contracts (coerce cv 'list)
                                     :stats (list (length new) (length ps) (length cv)
                                                  (count-if #'dc-wiped cv)
                                                  (loop for c across cv when (dc-buckets c) sum (count 1 (dc-buckets c))))))))))
      (unless ok (frontier-close fr)))))

(defun frontier-write-step (fo ist)
  "Write the frontier at N into FO from the step IST: account levels IST's; roots.dat and the
   regions merged in haddr order from frontier A's (unchanged contracts: their record and
   region copied) and the step's contracts (their new root and region; none when the root is
   emptyRoot), into the 16 parts `frontier-finish` joins."
  (let* ((fr (istep-fr ist)) (cs (istep-contracts ist))
         (nr (floor (fr-len fr "roots.dat") 64)) (nd (floor (fr-len fr "storage.dir") 64))
         (rsap (fr-sap fr "roots.dat")) (dsap (fr-sap fr "storage.dir")) (i 0) (j 0) (g -1) (fp nil)
         (h eita.state.snapshot::+header+) (empty (eita.mpt:empty-root-bytes)))
    (flet ((part (haddr)
             (loop while (< g (ash (aref haddr 0) -4))
                   do (when fp (fpart-close fp)) (setf fp (fpart-open fo (incf g))))
             fp))
      (loop
        (let* ((c (first cs))
               (cmp (cond ((>= i nr) (and c 1))
                          ((null c) -1)
                          (t (- (eita.state.snapshot::cmp-key (dc-haddr c) rsap (+ h (* 64 i)) 32))))))
          (cond ((null cmp) (return))
                ((minusp cmp)                ; an unchanged account: its record, and its region if any
                 (let* ((haddr (fr-octs fr "roots.dat" (* 64 i) 32)) (fp (part haddr)))
                   (fpart-root fp haddr (fr-octs fr "roots.dat" (+ (* 64 i) 32) 32))
                   (loop while (and (< j nd) (plusp (eita.state.snapshot::cmp-key haddr dsap (+ h (* 64 j)) 32))) do (incf j))
                   (when (and (< j nd) (zerop (eita.state.snapshot::cmp-key haddr dsap (+ h (* 64 j)) 32)))
                     (let ((rd (fr-int fr "storage.dir" (+ (* 64 j) 32) 1)) (roff (fr-int fr "storage.dir" (+ (* 64 j) 48) 8)))
                       (fpart-region fp haddr rd (fr-int fr "storage.dir" (+ (* 64 j) 40) 8)
                                     (lambda (o) (eita.state.snapshot::out-sap o (fr-sap fr "storage.frt") roff (region-bytes rd))))))
                   (incf i)))
                (t                           ; a changed contract (it replaces its old record)
                 (when (zerop cmp) (incf i))
                 (unless (equalp (dc-root c) empty)
                   (let ((fp (part (dc-haddr c))))
                     (fpart-root fp (dc-haddr c) (dc-root c))
                     (when (dc-levels c)
                       (fpart-region fp (dc-haddr c) (dc-d c) (dc-n c)
                                     (lambda (o) (dolist (l (dc-levels c)) (eita.state.snapshot::out-octets o l)))))))
                 (pop cs)))))
      (when fp (fpart-close fp)))))

;;; ------------------------------------------------------------ the state root

(defun manifest-root (m)
  "The :state-root of the manifest M, lower-case hex without 0x, or NIL."
  (let ((r (getf m :state-root)))
    (and r (string-downcase (if (and (> (length r) 1) (string-equal "0x" r :end2 2)) (subseq r 2) r)))))

(defun seconds-since (t0) (/ (- (get-internal-real-time) t0) (float internal-time-units-per-second)))

(defun incremental-check (s ls from threads expected frontier shadow m composition)
  "The incremental pass from the frontier FROM: prints its root, time and dirty set, and
   when the root is EXPECTED writes its frontier (FRONTIER; with SHADOW, beside it as
   frontier-N-incremental/, left unpublished in its tmp directory for the comparison).
   (values root-hex written-manifest tmp-directory) or NIL when it does not apply (said; the full pass decides)."
  (let ((t0 (get-internal-real-time)) (ist nil))
    (handler-case
        (multiple-value-bind (root st) (incremental-root s ls from threads)
          (setf ist st)
          (let ((hex (eita.mpt:bytes->hex root)) (written nil) (tmp nil))
            (destructuring-bind (nl na nc nw nb) (istep-stats ist)
              (format t "incremental root : ~A in ~,1F s from ~A (~D new layers; dirty: ~D account buckets, ~D contracts (~D wiped), ~D storage buckets)~%"
                      hex (seconds-since t0) from nl na nc nw nb))
            (when (and frontier expected (string-equal hex expected))
              (let ((fo (make-fout (if shadow (format nil "~A-incremental/" (string-right-trim "/" (namestring frontier))) frontier)
                                   (cons s ls) :levels (istep-levels ist))))
                (setf tmp (fout-tmp fo))
                (handler-case (progn (frontier-write-step fo ist)
                                     (setf written (frontier-finish fo root m nil nil composition :publish (not shadow))))
                  (error (e) (format t "frontier: not written: ~A~%" e)))
                (unless shadow (sb-ext:run-program "rm" (list "-rf" (fout-tmp fo)) :search t))))
            (frontier-close (istep-fr (shiftf ist nil)))
            (values hex written tmp)))
      (error (e)
        (when ist (frontier-close (istep-fr ist)))
        (format t "incremental: not used (~A): the full pass decides~%" e)
        nil))))

(defun snapshot-root (dir &key (threads (eita.state.snapshot:hardware-threads)) layers frontier from shadow)
  "(values root-hex expected-hex n-accounts n-slots) for the snapshot at DIR, or with
   LAYERS (layer directories, oldest first) for the state of that stack over it (Lean
   `view`): no merged snapshot is written. Signals when a fence misplaces a sampled record
   (`verify-fences`: the pass reads the base in order, the replay through its fences).
   FRONTIER (a directory, frontier-N/): the pass writes the stack's frontier there,
   published only when the root matches; a failure to write it changes no verdict.
   FROM (a verified anchor's frontier below the stack's top): the incremental pass, which
   decides on a MATCH (N-ACCOUNTS, N-SLOTS then NIL); else, or with SHADOW, the full pass
   runs too and decides, and both roots and times are printed."
  (let* ((s (eita.state.snapshot:snap-open dir))
         (ls (reverse (mapcar #'eita.state.snapshot:snap-open layers)))   ; newest first
         (threads (max 1 threads)) (fo nil) (shadow-dir nil)
         (m (eita.state.snapshot:snap-manifest (or (first ls) s))) (expected (manifest-root m))
         (composition (eita.state.snapshot:composition-string (mapcar #'eita.state.snapshot:component-of (cons s (reverse ls))))))
    (unwind-protect
         (multiple-value-bind (incr shadow-m tmp)
             (progn (mapc #'eita.state.snapshot:verify-fences (cons s ls))
                    (and from (incremental-check s ls from threads expected frontier shadow m composition)))
           (when shadow (setf shadow-dir tmp))
           (if (and incr (not shadow) expected (string-equal incr expected))
               (values incr expected nil nil)
               (let ((t0 (get-internal-real-time)))
                 (setf fo (and frontier (make-fout frontier (cons s ls))))
                 (multiple-value-bind (root na ns) (snapshot-root-2 s ls threads fo)
                   (unless (or ls (= ns (eita.state.snapshot:snap-n-slots s)))
                     (error "~A: ~D storage records seen, manifest says ~D" dir ns (eita.state.snapshot:snap-n-slots s)))
                   (let ((hex (eita.mpt:bytes->hex root)))
                     (when from
                       (format t "full pass root : ~A in ~,1F s~%" hex (seconds-since t0))
                       (when incr
                         (format t "incremental: ~:[DISAGREES with~;agrees with~] the full pass~%" (string-equal incr hex))))
                     (when (and fo expected (string-equal expected hex))
                       (handler-case
                           (let ((full-m (frontier-finish fo root m na ns composition)))
                             (when shadow-m     ; the two frontiers, file by file (sizes and FNV)
                               (format t "frontier: incremental vs full:~{ ~A ~:[differs~;same~]~^,~}~%"
                                       (loop for f in (getf full-m :files)
                                             append (list (first f) (equal f (assoc (first f) (getf shadow-m :files) :test #'string=)))))))
                         (error (e) (format t "frontier: not written: ~A~%" e))))
                     (values hex expected na ns))))))
      (when fo (sb-ext:run-program "rm" (list "-rf" (fout-tmp fo)) :search t))
      (when shadow-dir (sb-ext:run-program "rm" (list "-rf" shadow-dir) :search t))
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
  (let* ((shadow (and (member "--shadow" args :test #'string=) (setf args (remove "--shadow" args :test #'string=)) t))
         (opts (loop for o in '("--parent" "--emit-frontier" "--from")
                     collect (let ((p (position o args :test #'string=)))
                               (when p (prog1 (nth (1+ p) args) (setf args (append (subseq args 0 p) (nthcdr (+ p 2) args))))))))
         (dir (progn (when (first opts) (exit-with-parent (parse-integer (first opts)))) (first args)))
         (threads (find-if (lambda (a) (every #'digit-char-p a)) (rest args)))
         (layers (remove threads (rest args))))
    (unless dir (format t "usage: eita check-root [--parent PID] [--emit-frontier DIR] [--from FRONTIER [--shadow]] <snap-dir> [<layer-dir> ...] [threads]~%") (sb-ext:quit :unix-status 2))
    (multiple-value-bind (root expected na ns)
        (apply #'snapshot-root dir :layers layers :frontier (second opts) :from (third opts) :shadow shadow
               (and threads (list :threads (parse-integer threads))))
      (when na (format t "~&parsed ~D accounts, ~D slots (snapshot)~%" na ns))
      (format t "~&CL trie root : ~A~%" root)
      (when expected (format t "snapshot root: ~A~%" expected))
      (if (and expected (string-equal root expected))
          (progn (format t "MATCH~%") (sb-ext:quit :unix-status 0))
          (progn (format t "~A~%" (if expected "MISMATCH" "(no state root to compare)"))
                 (sb-ext:quit :unix-status 1))))))

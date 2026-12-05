;;;; state/root.lisp — the state root of a binary snapshot stack (snap-N/ and its layers),
;;;; streaming.
;;;;
;;;;   eita check-root [--parent PID] <snap-dir> [<layer-dir> ...] [threads]
;;;;
;;;; Prints `CL trie root : <hex>` and MATCH / MISMATCH against the manifest's
;;;; :state-root (the header root it was written for); root-check-finish! reads the root
;;;; line. Exit 0 on MATCH. THREADS defaults to the hardware thread count. --parent PID
;;;; (the replay's spawn): exit as soon as process PID is no longer the parent.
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

(defun assemble (d refs)
  "Lean `assemble`: the root node over the frontier REFS (16^D references by prefix, NIL
   for none, D >= 1): the branch over the references one level down, where the reference at
   a prefix above the frontier is the branch over its 16 children, referenced, or NIL when
   they are all absent (Lean `refAt`)."
  (flet ((branch (v start)
           (eita.mpt:rlp-list* (nconc (loop for i from start below (+ start 16) collect (or (aref v i) *empty-item*))
                                      (list *empty-item*)))))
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

;;; ------------------------------------------------------------ the pass over a stack
;;;
;;; A stack is the trie's own order: accounts.dat by keccak(addr), storage.dat by
;;; (keccak(addr), keccak(slot)), each account's slots one run right where its record sits.
;;; So nothing is hashed, sorted or partitioned: each of the 16 top-nibble groups of the
;;; key space goes through `compose-accounts-2` (the base and the layers composed, as major
;;; compaction composes them) into two stack tries, an account's storage trie first, then
;;; its leaf in the account trie, and SPLIT-ROOT combines the groups. Memory per thread: the
;;; two tries' 64 frames; the base's mapped pages are released behind the scan.

(defun snapshot-root-2 (s ls threads)
  "(values root-bytes n-accounts n-slots) of the base S under the layers LS (newest
   first): the state the stack reads as (Lean `view`, S1 applied)."
  (let ((na 0) (ns 0) (lock (sb-thread:make-mutex)))
    (eita.state.snapshot:advise-sequential (eita.state.snapshot:snap-acct s))   ; each range is a scan
    (eita.state.snapshot:advise-sequential (eita.state.snapshot:snap-slot-map s))
    (flet ((feed (st g w)
             (declare (ignore w))
             (let ((sst (make-stack-trie 0)) (key (make-array 32 :element-type '(unsigned-byte 8))) (a 0) (n 0))
               (declare (type fixnum a n))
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
                        (st-push st key 0 (eita.mpt:account-leaf-value nonce balance (st-root-bytes (st-finish sst)) codehash))
                        (incf a))
                      (st-reset sst 0)))
                  :release t))
               (sb-thread:with-mutex (lock) (incf na a) (incf ns n)))))
      (values (st-root-bytes (split-root 16 (lambda (g)
                                                  (multiple-value-bind (lo hi) (eita.state.snapshot::key-range g 4 32)
                                                    (some (lambda (x) (let ((r (eita.state.snapshot:snap-run x :accounts lo hi)))
                                                                        (< (eita.state.snapshot::run-i r) (eita.state.snapshot::run-j r))))
                                                          (cons s ls))))
                                             #'feed threads))
              na ns))))

;;; ------------------------------------------------------------ the state root

(defun manifest-root (s)
  "The :state-root of S's manifest, lower-case hex without 0x, or NIL."
  (let ((r (getf (eita.state.snapshot:snap-manifest s) :state-root)))
    (and r (string-downcase (if (and (> (length r) 1) (string-equal "0x" r :end2 2)) (subseq r 2) r)))))

(defun snapshot-root (dir &key (threads (eita.state.snapshot:hardware-threads)) layers)
  "(values root-hex expected-hex n-accounts n-slots) for the snapshot at DIR, or with
   LAYERS (layer directories, oldest first) for the state of that stack over it (Lean
   `view`): no merged snapshot is written. Signals when a fence misplaces a sampled record
   (`verify-fences`: the pass reads the base in order, the replay through its fences)."
  (let ((s (eita.state.snapshot:snap-open dir))
        (ls (reverse (mapcar #'eita.state.snapshot:snap-open layers))))   ; newest first
    (unwind-protect
         (multiple-value-bind (root na ns) (progn (mapc #'eita.state.snapshot:verify-fences (cons s ls))
                                                  (snapshot-root-2 s ls (max 1 threads)))
           (unless (or ls (= ns (eita.state.snapshot:snap-n-slots s)))
             (error "~A: ~D storage records seen, manifest says ~D" dir ns (eita.state.snapshot:snap-n-slots s)))
           (values (eita.mpt:bytes->hex root) (manifest-root (or (first ls) s)) na ns))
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
  (let* ((p (position "--parent" args :test #'string=))
         (args (if p
                   (progn (exit-with-parent (parse-integer (nth (1+ p) args)))
                          (append (subseq args 0 p) (nthcdr (+ p 2) args)))
                   args))
         (dir (first args))
         (threads (find-if (lambda (a) (every #'digit-char-p a)) (rest args)))
         (layers (remove threads (rest args))))
    (unless dir (format t "usage: eita check-root [--parent PID] <snap-dir> [<layer-dir> ...] [threads]~%") (sb-ext:quit :unix-status 2))
    (multiple-value-bind (root expected na ns)
        (if threads
            (snapshot-root dir :threads (parse-integer threads) :layers layers)
            (snapshot-root dir :layers layers))
      (format t "~&parsed ~D accounts, ~D slots (snapshot)~%" na ns)
      (format t "~&CL trie root : ~A~%" root)
      (when expected (format t "snapshot root: ~A~%" expected))
      (if (and expected (string-equal root expected))
          (progn (format t "MATCH~%") (sb-ext:quit :unix-status 0))
          (progn (format t "~A~%" (if expected "MISMATCH" "(no state root to compare)"))
                 (sb-ext:quit :unix-status 1))))))

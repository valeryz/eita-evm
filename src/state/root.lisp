;;;; state/root.lisp — the state root of a binary snapshot stack (snap-N/ and its layers):
;;;; streaming, or incremental from a verified frontier.
;;;;
;;;;   eita check-root [--parent PID] [--emit-frontier DIR] [--from FRONTIER-DIR COMPOSITION]
;;;;                   <snap-dir> [<layer-dir> ...] [threads]
;;;;
;;;; Prints `CL trie root : <hex>` and MATCH / MISMATCH against the manifest's
;;;; :state-root (the header root it was written for); root-check-finish! reads the root
;;;; line. Exit 0 on MATCH. THREADS defaults to the hardware thread count. --parent PID
;;;; (the replay's spawn): exit as soon as process PID is no longer the parent. --emit-frontier
;;;; DIR: the check writes the stack's frontier (frontier-N/), published on MATCH only.
;;;; --from: start from FRONTIER-DIR (a published frontier-A/) and COMPOSITION, the stack it
;;;; was published for (an anchors.sexp composition; its components beside <snap-dir>).
;;;;
;;;; ONE PASS, TWO DIRTY SETS (`check-pass`). Every trie (the account trie, each storage trie)
;;;; is held as its frontier: the reference to the subtrie under every prefix of its depth
;;;; (`frontier-depth`), and the branches above it. The pass rebuilds the DIRTY buckets, each
;;;; from the contiguous leaves the hashed-order stack holds under its prefix (a stack build
;;;; at the bucket's depth, `bucketer`), and recomputes the branches above them
;;;; (`levels-root`). The full pass is that pass with no frontier and every bucket dirty; with
;;;; --from, the dirty buckets are those a component of one stack and not the other holds a key
;;;; under (Lean `Persist.Layered.applyAll_agree_*`; `Trie.Frontier.frontierOK_stepBy`). A
;;;; check --from that does not apply (another base, a frontier missing) is the full pass.
;;;;
;;;; MEMORY DOES NOT GROW WITH THE STATE. A trie is never held: leaves arrive in key order
;;;; and go through a STACK TRIE (the open rightmost path, at most 64 frames of 16 child
;;;; references), every node being RLP-encoded and hashed the moment its key range closes —
;;;; the same node encoding as mpt.lisp `patricialise` (Trie.lean), whose items it reuses;
;;;; `Evm.Trie.Stack` is the Lean statement of this build. What is held is the account trie's
;;;; levels (32·16^D bytes at depth D: 0.57 GB at D = 6) and, per worker, one storage trie's.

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
;;; BASE is the depth the paths start at (0 for a whole trie; D for a bucket at depth D).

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

(defun octets (n) (make-array n :element-type '(unsigned-byte 8) :initial-element 0))

;;; ------------------------------------------------------------ the frontier
;;;
;;; lean/Evm/Trie/Frontier.lean, one to one. A trie's frontier at depth D is the reference to
;;; the subtrie under every D-nibble prefix (`subRef`; zero where no key has the prefix).
;;; Under DenseAbove D (every prefix shorter than D with keys under it is a branch with two or
;;; more children) the root node is the dense branches over it (`assemble` over `refAt`,
;;; `patricialise_assemble`). LEVELS: a vector, index k = 1..D, of 32·16^k octets, the entry
;;; for prefix q at 32q: the frontier (k = D) and the branch references above it.

(defconstant +region-min+ 128 "A trie of fewer leaves has no frontier: it is rebuilt whole.")

(defun frontier-depth (n)
  "The frontier depth of a trie of N leaves: round(log16(N/32)), at most 6; 0 (none) under
   +REGION-MIN+."
  (if (< n +region-min+) 0 (min 6 (round (log (/ n 32d0) 16)))))

(defun in-band-p (n d)
  "A trie of N leaves keeps its depth D within the hysteresis band (|log16(N/32) - D| <= 0.75)."
  (and (>= n +region-min+) (<= (abs (- (log (/ n 32d0) 16) d)) 0.75)))

(defun make-levels (d)
  (let ((lv (make-array (1+ d) :initial-element nil)))
    (loop for k from 1 to d do (setf (aref lv k) (octets (* 32 (expt 16 k)))))
    lv))

(defun read-levels (sap off d &optional (lv (make-levels d)))
  "The levels stored at SAP+OFF, bottom (D) first, as `frontier-finish` writes them, into LV."
  (loop for k from d downto 1
        do (copy-sap sap off (length (aref lv k)) (aref lv k)) (incf off (length (aref lv k))))
  lv)

(defun entry-p (level i)
  (let ((o (* 32 i))) (find-if-not #'zerop level :start o :end (+ o 32))))

(defun branch-hash (level q)
  "Lean `refAt` one level up: keccak of the branch over LEVEL's entries 16Q..16Q+15."
  (eita.mpt:%keccak
   (eita.mpt:rlp-encode
    (eita.mpt:rlp-list* (nconc (loop for i from (* 16 q) below (* 16 (1+ q))
                                     collect (if (entry-p level i) (eita.mpt:rlp-bytes (subseq level (* 32 i) (* 32 (1+ i)))) *empty-item*))
                               (list *empty-item*))))))

(defun levels-root (lv d dirty)
  "Lean `Trie1.root` over a stepped frontier (`stepFrontierBy`): level D of LV holds the
   frontier with the DIRTY buckets rebuilt (:ALL, or their ascending prefixes: any superset
   of the written ones, `frontierOK_stepBy`). Recompute the branches above them, levels
   D-1..1 (a branch with no dirty bucket under it keeps its reference, `refAt_step_clean`),
   checking DenseAbove on each. The root's bytes, NIL for no keys, :SPARSE when a branch has
   one child (the trie is then rebuilt whole, Lean `rootN`)."
  (flet ((children (level q) (loop for i from (* 16 q) below (* 16 (1+ q)) count (entry-p level i))))
    (loop for k from d above 1
          do (let ((level (aref lv k)) (above (aref lv (1- k)))
                   (up (if (eq dirty :all) :all
                           (let ((u '())) (dolist (p dirty (nreverse u)) (unless (eql (ash p -4) (first u)) (push (ash p -4) u)))))))
               (flet ((one (q)
                        (case (children level q)
                          (0 (fill above 0 :start (* 32 q) :end (* 32 (1+ q))))
                          (1 (return-from levels-root :sparse))
                          (t (replace above (branch-hash level q) :start1 (* 32 q))))))
                 (if (eq up :all) (dotimes (q (expt 16 (1- k))) (one q)) (mapc #'one up)))
               (setf dirty up)))
    (case (children (aref lv 1) 0) (0 nil) (1 :sparse) (t (branch-hash (aref lv 1) 0)))))

;;; A BUCKETER is `stepFrontier`'s rebuild of the dirty buckets (Lean `buildFrontier`, its runs):
;;; leaves pushed in key order, a stack build at base D per bucket, its reference (`subRef`, a
;;; 32-byte hash: a subtrie over 32-byte keys at depth <= 6 never inlines) into the level.

(defstruct (bucketer (:constructor make-bucketer (d level &aux (st (make-stack-trie d)))) (:conc-name bk-))
  (d 0 :type fixnum) level st (cur -1 :type fixnum))

(defun key-prefix (key off d)
  (let ((p 0))
    (dotimes (j d p)
      (let ((b (aref key (+ off (ash j -1))))) (setf p (+ (* 16 p) (if (evenp j) (ash b -4) (logand b 15))))))))

(defun bk-flush (bk)
  (when (>= (bk-cur bk) 0)
    (let ((r (eita.mpt:node-ref (st-finish (bk-st bk)))))
      (unless (and (eq (car r) :bytes) (= 32 (length (cdr r))))
        (error "a frontier entry at depth ~D is not a 32-byte reference" (bk-d bk)))
      (replace (bk-level bk) (cdr r) :start1 (* 32 (bk-cur bk)))
      (setf (bk-cur bk) -1))))

(defun bk-push (bk key off value)
  (let ((p (key-prefix key off (bk-d bk))))
    (unless (= p (bk-cur bk))
      (bk-flush bk) (st-reset (bk-st bk) (bk-d bk)) (setf (bk-cur bk) p))
    (st-push (bk-st bk) key off value)))

(defvar *big-levels* nil
  "The one storage trie's levels at depth 6 (0.57 GB), reused under `*big-level*`.")

(defun storage-levels (d)
  "Levels for a storage trie at depth D, zeroed: at 6 the shared ones (the caller holds
   `*big-level*`), so the heap holds at most one besides the account trie's."
  (if (< d 6) (make-levels d)
      (let ((lv (or *big-levels* (setf *big-levels* (make-levels d)))))
        (loop for k from 1 to d do (fill (aref lv k) 0))
        lv)))

(defun whole-root (d st feed)
  "(values root levels) of the trie whose leaves (FEED push) pushes, push = (lambda (key off
   value)), with every bucket at depth D dirty; at D = 0, or when a branch above the frontier
   has one child, the stack build ST (base 0) of the whole (Lean `rootN`), LEVELS NIL. ROOT
   NIL: no keys. FEED is called again for the fallback."
  (if (plusp d)
      (let* ((lv (storage-levels d)) (bk (make-bucketer d (aref lv d))))
        (funcall feed (lambda (k o v) (bk-push bk k o v)))
        (bk-flush bk)
        (let ((r (levels-root lv d :all)))
          (if (eq r :sparse) (whole-root 0 st feed) (values r (and r lv)))))
      (progn (st-reset st 0)
             (funcall feed (lambda (k o v) (st-push st k o v)))
             (let ((i (st-finish st))) (values (and i (st-root-bytes i)) nil)))))

(defvar *big-level* (sb-thread:make-mutex :name "one depth-6 storage trie at a time")
  "A storage trie at depth 6 holds 0.57 GB of levels: one at a time, whatever the threads.")

(defmacro with-levels-of ((d) &body body)
  `(flet ((body () ,@body)) (if (>= ,d 6) (sb-thread:with-mutex (*big-level*) (body)) (body))))

;;; ------------------------------------------------------------ the worker pool

(defstruct (counter (:constructor make-counter ())) (next 0 :type sb-ext:word))

(defun run-pool (nthreads ntasks fn)
  "Call FN on each task index 0..NTASKS-1 from NTHREADS threads (a pool of 1 is the serial
   path). An error in a worker is re-signalled here once every thread has stopped."
  (let* ((c (make-counter)) (lock (sb-thread:make-mutex)) (failure nil)
         (threads
           (loop repeat (max 1 (min nthreads ntasks))
                 collect (sb-thread:make-thread
                          (lambda ()
                            (handler-case
                                (loop (let ((i (sb-ext:atomic-incf (counter-next c))))
                                        (when (or (>= i ntasks) failure) (return))
                                        (funcall fn i)))
                              (error (e)
                                (sb-thread:with-mutex (lock) (setf failure (or failure e))))))
                          :name "snapshot-root worker"))))
    (mapc #'sb-thread:join-thread threads)
    (when failure (error failure))))

;;; ------------------------------------------------------------ frontier-N/ on disk
;;;
;;; docs/state-snapshot-format.md §7: what the next check starts from, written by every check
;;; (`--emit-frontier`) as it goes. The 16 key groups write parts (part-G.frt/.dir/.roots) that
;;; the finish joins in key order; a check from a seed copies the seed's records of every
;;; contract it did not touch (`fpart-merge`), so either way a part holds its group in full.
;;; A trie's levels are written only when they are its frontier (dense, `levels-root`): else a
;;; contract gets no region (it is rebuilt whole) and the account trie no frontier.

(defstruct (seed (:constructor %make-seed))
  dir manifest maps idx (roots-n 0) (dir-n 0))

(defstruct (fout (:constructor %make-fout)) tmp final d (parts (make-array 16 :initial-element nil)))
(defstruct (fpart (:constructor %make-fpart))
  frt dir roots (idx (make-array 65536 :element-type '(unsigned-byte 32) :initial-element 0))
  (regions 0) (roots-n 0) (whole 0) (by-depth (make-array 7 :initial-element 0))
  (ri 0) (rj 0) (di 0) (dj 0)           ; the seed's roots.dat and storage.dir records of the group
  (marks (make-array 3 :initial-element nil)))  ; how far the seed's files are copied and released

(defun make-fout (final d)
  "The frontier at account depth D the check writes, to be published as FINAL; NIL (said) when
   D < 2 (the account trie is rebuilt whole)."
  (let* ((f (string-right-trim "/" (namestring final))) (p (1+ (or (position #\/ f :from-end t) -1)))
         (tmp (format nil "~A.tmp-~A/" (subseq f 0 p) (subseq f p))))
    (if (< d 2)
        (progn (format t "frontier: none (account depth ~D: rebuilt whole)~%" d) nil)
        (progn (sb-ext:run-program "rm" (list "-rf" tmp) :search t)
               (ensure-directories-exist tmp)
               (%make-fout :tmp tmp :final (format nil "~A/" f) :d d)))))

(defun fpart-open (fo g seed)
  (flet ((o (ext) (ss::make-out (format nil "~Apart-~D.~A" (fout-tmp fo) g ext))))
    (let ((fp (%make-fpart :frt (o "frt") :dir (o "dir") :roots (o "roots"))))
      (when seed
        (flet ((at (q) (if (< q (ash 1 20)) (aref (seed-idx seed) q) (seed-roots-n seed))))
          (setf (fpart-ri fp) (at (ash g 16)) (fpart-rj fp) (at (ash (1+ g) 16))
                (fpart-di fp) (seed-dir-bound seed g) (fpart-dj fp) (seed-dir-bound seed (1+ g)))))
      (setf (aref (fout-parts fo) g) fp))))

(defun out-pad (o align)
  (let ((pos (ss::out-bytes-total o)))
    (ss::out-octets o (octets (- (* align (ceiling pos align)) pos)))))

(defun fpart-root (fp top write)
  "A roots.dat record, which (WRITE out) writes; TOP: its key's first 24 bits (roots.idx)."
  (funcall write (fpart-roots fp))
  (incf (fpart-roots-n fp))
  (incf (aref (fpart-idx fp) (ldb (byte 16 4) top))))

(defun fpart-region (fp haddr d n write)
  "A region (storage.frt) and its storage.dir record; (WRITE out) writes its levels."
  (let ((f (fpart-frt fp)) (rec (octets 64)))
    (out-pad f (if (> d 1) 4096 512))
    (replace rec haddr)
    (setf (aref rec 32) d)
    (ss::put-be rec 40 n 8)
    (ss::put-be rec 48 (ss::out-bytes-total f) 8) ; the part's; the join adds its start
    (funcall write f)
    (ss::out-octets (fpart-dir fp) rec)
    (incf (fpart-regions fp)) (incf (aref (fpart-by-depth fp) d))))

(defun region-bytes (d) (* 32 (loop for k from 1 to d sum (expt 16 k))))

(defun fpart-release (fp k m off)
  "The copy of the seed's mapping M (K: 0 roots.dat, 1 storage.dir, 2 storage.frt) has passed
   OFF: drop its pages behind, in steps of 64 MB (the groups copy at once, each its own range)."
  (let ((at (aref (fpart-marks fp) k)))
    (cond ((null at) (setf (aref (fpart-marks fp) k) off))
          ((>= (- off at) ss::+release-step+) (ss:release-range m at off) (setf (aref (fpart-marks fp) k) off)))))

(defun fpart-merge (fp seed key below at)
  "Take the seed's records of the group below KEY (all of them: KEY NIL), BELOW :COPY into FP
   or :DROP, then those AT KEY (:COPY, :DROP, or :STOP: left for later). Outside the dirty
   buckets everything is copied (the untouched tries, as the seed holds them); inside one a
   contract's records are copied when no differing component touched it, the rest dropped (a
   key the stack no longer holds included)."
  (when seed
    (flet ((next (i j sap stride)
             (and (< i j) (let ((c (if key (ss::cmp-key key sap (+ ss::+header+ (* stride i)) 32) 1)))
                            (cond ((plusp c) below) ((and (zerop c) (not (eq at :stop))) at))))))
      (let ((rs (seed-sap seed "roots.dat")) (ds (seed-sap seed "storage.dir")) (fs (seed-sap seed "storage.frt")))
        (loop for a = (next (fpart-ri fp) (fpart-rj fp) rs 64) while a
              do (let ((off (+ ss::+header+ (* 64 (fpart-ri fp)))))
                   (when (eq a :copy) (fpart-root fp (ss:sap-be rs off 3) (lambda (o) (ss::out-sap o rs off 64))))
                   (incf (fpart-ri fp))
                   (fpart-release fp 0 (seed-map seed "roots.dat") (+ off 64))))
        (loop for a = (next (fpart-di fp) (fpart-dj fp) ds 64) while a
              do (let* ((off (+ ss::+header+ (* 64 (fpart-di fp))))
                        (d (sb-sys:sap-ref-8 ds (+ off 32))))
                   (when (eq a :copy)
                     (fpart-region fp (copy-sap ds off 32 (octets 32)) d (ss:sap-be ds (+ off 40) 8)
                                   (lambda (o) (ss::out-sap o fs (ss:sap-be ds (+ off 48) 8) (region-bytes d)))))
                   (fpart-release fp 2 (seed-map seed "storage.frt") (+ (ss:sap-be ds (+ off 48) 8) (region-bytes d)))
                   (incf (fpart-di fp))
                   (fpart-release fp 1 (seed-map seed "storage.dir") (+ off 64))))))))

(defun fpart-contract (fp seed haddr root n region)
  "An account whose storage the pass computed: N slots, ROOT (NIL: none), REGION (d . levels)
   its frontier or NIL. Replaces the seed's records of HADDR."
  (fpart-merge fp seed haddr :drop :drop)
  (when root (fpart-root fp (ss:octets->int haddr 0 3) (lambda (o) (ss::out-octets o haddr) (ss::out-octets o root))))
  (cond (region (destructuring-bind (d . lv) region
                  (fpart-region fp haddr d n (lambda (o) (loop for k from d downto 1 do (ss::out-octets o (aref lv k)))))))
        ((>= n +region-min+) (incf (fpart-whole fp)))))

(defun fpart-close (fp seed)
  (fpart-merge fp seed nil :copy nil)
  (out-pad (fpart-frt fp) 4096)                 ; the joined regions keep their alignment
  (dolist (o (list (fpart-frt fp) (fpart-dir fp) (fpart-roots fp))) (ss::out-close o 0 0 0 0 0 0)))

(defun join-parts (o paths &optional (fix (lambda (buf n g) (declare (ignore buf n g)))))
  "Append the data of the part files PATHS to O in order, deleting them; (FIX buf n g) may
   rewrite part G's bytes first."
  (let ((buf (make-array ss::+wbuf+ :element-type '(unsigned-byte 8))))
    (loop for p in paths for g from 0
          do (with-open-file (in p :element-type '(unsigned-byte 8))
               (file-position in ss::+header+)
               (loop for n = (read-sequence buf in) while (plusp n)
                     do (funcall fix buf n g)
                        (ss::out-octets o (if (= n (length buf)) buf (subseq buf 0 n)))))
             (delete-file p))))

(defun frontier-finish (fo lv manifest na ns)
  "Join the parts, write the account levels LV and the manifest, publish FO's directory (tmp,
   then rename) and keep the two newest frontiers beside it. Prints what it wrote."
  (let* ((t0 (get-internal-real-time)) (tmp (fout-tmp fo)) (d (fout-d fo))
         (cid (getf manifest :chain-id)) (blk (getf manifest :block))
         (parts (coerce (fout-parts fo) 'list))
         (files '()))
    (flet ((out (name) (ss::make-out (concatenate 'string tmp name)))
           (close-as (name o table count recsize)
             (push (list* name (ss::out-close o table count recsize 0 cid blk)) files)
             (second (first files)))
           (paths (ext) (loop for g below 16 collect (format nil "~Apart-~D.~A" tmp g ext)))
           (sum (f) (reduce #'+ parts :key f)))
      (let ((o (out "accounts.frt")))
        (loop for k from d downto 1 do (ss::out-octets o (aref lv k)))
        (close-as "accounts.frt" o 9 (/ (region-bytes d) 32) 32))
      (let* ((sizes (mapcar (lambda (p) (with-open-file (s p :element-type '(unsigned-byte 8)) (- (file-length s) ss::+header+)))
                            (paths "frt")))
             (starts (loop with at = ss::+header+ for s in sizes collect at do (incf at s)))
             (o (out "storage.frt")))
        (join-parts o (paths "frt"))
        (close-as "storage.frt" o 10 (sum #'fpart-regions) 0)
        (setf o (out "storage.dir"))
        (join-parts o (paths "dir")
                    (lambda (buf n g)
                      (loop for i from 48 below n by 64
                            do (ss::put-be buf i (+ (nth g starts) (ss:octets->int buf i (+ i 8))) 8))))
        (close-as "storage.dir" o 11 (sum #'fpart-regions) 64))
      (let ((o (out "roots.dat")))
        (join-parts o (paths "roots"))
        (close-as "roots.dat" o 12 (sum #'fpart-roots-n) 64))
      (let ((o (out "roots.idx")) (at 0))
        (dolist (fp parts) (loop for c across (fpart-idx fp) do (ss::out-int o at 4) (incf at c)))
        (close-as "roots.idx" o 13 (ash 1 20) 4))
      (ss::finish-manifest
       tmp (list :version 2 :kind :frontier :chain-id cid :block blk :state-root (getf manifest :state-root)
                 :t 32 :hysteresis 0.75 :account-depth d)
       (list :accounts na :storage ns :regions (sum #'fpart-regions) :roots (sum #'fpart-roots-n))
       files "eita check-root")
      (let ((parent (subseq (fout-final fo) 0 (1+ (position #\/ (fout-final fo) :end (1- (length (fout-final fo))) :from-end t)))))
        (ss:snap-publish parent blk tmp :final (fout-final fo))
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

;;; ------------------------------------------------------------ the seed: frontier-A/ mapped

(defun seed-map (sd file) (cdr (assoc file (seed-maps sd) :test #'string=)))
(defun seed-sap (sd file) (ss:mapping-sap (seed-map sd file)))

(defun seed-open (dir)
  (let* ((dir (namestring (ss::as-dir dir)))
         (m (or (ss:snap-sealed-p dir) (error "frontier ~A is not complete" dir)))
         (sd (%make-seed :dir dir :manifest m
                         :maps (mapcar (lambda (f) (cons f (ss::map-file (concatenate 'string dir f))))
                                       '("accounts.frt" "storage.frt" "storage.dir" "roots.dat" "roots.idx"))
                         :roots-n (getf (getf m :counts) :roots) :dir-n (getf (getf m :counts) :regions)
                         :idx (make-array (ash 1 20) :element-type '(unsigned-byte 32)))))
    (dotimes (q (ash 1 20) sd)
      (setf (aref (seed-idx sd) q) (ss:sap-be (seed-sap sd "roots.idx") (+ ss::+header+ (* 4 q)) 4)))))

(defun seed-close (sd) (when sd (mapc (lambda (c) (ss::unmap (cdr c))) (seed-maps sd))))

(defun seed-root (sd hkey)
  "The storage root the seed holds for the account HKEY (roots.dat through roots.idx), or NIL."
  (let* ((q (ash (ss:octets->int hkey 0 3) -4)) (sap (seed-sap sd "roots.dat"))
         (j (if (< (1+ q) (ash 1 20)) (aref (seed-idx sd) (1+ q)) (seed-roots-n sd))))
    (loop for i from (aref (seed-idx sd) q) below j
          for off = (+ ss::+header+ (* 64 i))
          when (zerop (ss::cmp-key hkey sap off 32)) return (copy-sap sap (+ off 32) 32 (octets 32)))))

(defun seed-dir-search (sd key)
  "The first storage.dir record whose haddr is >= KEY (32 octets)."
  (let ((sap (seed-sap sd "storage.dir")) (lo 0) (hi (seed-dir-n sd)))
    (loop while (< lo hi)
          do (let ((mid (ash (+ lo hi) -1)))
               (if (minusp (ss::cmp-key key sap (+ ss::+header+ (* 64 mid)) 32))
                   (setf hi mid) (setf lo (1+ mid)))))
    (if (and (plusp lo) (zerop (ss::cmp-key key sap (+ ss::+header+ (* 64 (1- lo))) 32))) (1- lo) lo)))

(defun seed-dir-bound (sd g)
  (if (> g 15) (seed-dir-n sd) (seed-dir-search sd (ss:key-range g 4 32))))

(defun seed-region (sd hkey)
  "(values d n offset) of the seed's region for the account HKEY (storage.dir), or NIL."
  (let ((i (seed-dir-search sd hkey)) (sap (seed-sap sd "storage.dir")))
    (when (and (< i (seed-dir-n sd)) (zerop (ss::cmp-key hkey sap (+ ss::+header+ (* 64 i)) 32)))
      (let ((off (+ ss::+header+ (* 64 i))))
        (values (sb-sys:sap-ref-8 sap (+ off 32)) (ss:sap-be sap (+ off 40) 8) (ss:sap-be sap (+ off 48) 8))))))

;;; ------------------------------------------------------------ the pass over a stack
;;;
;;; A stack is the trie's own order: accounts.dat by keccak(addr), storage.dat by
;;; (keccak(addr), keccak(slot)), each account's slots one run right where its record sits. So
;;; nothing is hashed, sorted or partitioned: each of the 16 top-nibble groups of the key space
;;; is one task; its dirty account buckets (all of them in the full pass) go through
;;; `compose-accounts-2` (the base and the layers composed, as compaction composes them) into a
;;; bucketer, each account's storage root computed first (`contract-root`).

(defstruct (cx (:conc-name cx-))
  base layers                   ; the stack checked: its base and layers, newest first
  seed a-layers diff            ; a check from a seed: frontier-A, A's layers (newest first), the differing components
  (d 0) lv fo                   ; the account trie's depth and levels; the frontier written, or NIL
  (na 0) (ns 0) (lock (sb-thread:make-mutex)))

(defstruct (gx (:conc-name gx-))
  cx g fp (slots (make-hash-table)) (wiped (make-hash-table))
  (st (make-stack-trie)) (key (octets 32)) (hkey (octets 32)) (na 0) (ns 0))

(defun slot-leaf (sap off) (eita.mpt:rlp-encode (eita.mpt:rlp-bytes (minimal-be sap (+ off 64) 32))))

(defun count-slots (layers base hkey lo hi)
  (ss:compose-range (ss::slot-runs layers base hkey lo hi) (lambda (s o) (declare (ignore s o))) :drop-zero 64))

(defun contract-done (gx hkey root n region before)
  "The account HKEY's storage computed: N slots (BEFORE of them at the seed), ROOT (NIL: none),
   REGION (d . levels) its frontier or NIL; written out while its levels are held."
  (incf (gx-ns gx) (- n before))
  (when (gx-fp gx) (fpart-contract (gx-fp gx) (cx-seed (gx-cx gx)) hkey root n region))
  root)

(defun step-region (gx hkey d n lv tops)
  "Lean `stepFrontierBy` on one storage trie: its seed region at depth D (N slots, levels LV
   read from the seed), the buckets under TOPS (its dirty slots' first six nibbles,
   descending) rebuilt. Its root, or NIL when the step leaves DenseAbove or the depth's band
   (the caller rebuilds it whole); a stepped trie has keys (an empty one is out of band)."
  (let* ((cx (gx-cx gx)) (base (cx-base cx)) (h (ss:octets->int hkey)) (key (gx-key gx))
         (dirty (let ((u '())) (dolist (tp tops u) (let ((q (ash tp (* -4 (- 6 d))))) (unless (eql q (first u)) (push q u))))))
         (bk (make-bucketer d (aref lv d))) (n0 n))
    (dolist (q dirty)
      (fill (aref lv d) 0 :start (* 32 q) :end (* 32 (1+ q)))
      (multiple-value-bind (lo hi) (ss:key-range (logior (ash h (* 4 d)) q) (+ 256 (* 4 d)) 64)
        (incf n (ss:compose-range
                 (ss::slot-runs (cx-layers cx) base hkey lo hi)
                 (lambda (sap off) (copy-sap sap (+ off 32) 32 key) (bk-push bk key 0 (slot-leaf sap off)))
                 :drop-zero 64))
        (decf n (count-slots (cx-a-layers cx) base hkey lo hi))))
    (bk-flush bk)
    (let ((r (levels-root lv d dirty)))
      (when (and r (not (eq r :sparse)) (in-band-p n d))
        (contract-done gx hkey r n (cons d lv) n0)))))

(defun whole-contract (gx hkey)
  "The account HKEY's storage trie rebuilt whole, at the depth its records in the stack give
   (an upper bound of its slots): its root, or NIL."
  (let ((cx (gx-cx gx)) (key (gx-key gx)))
    (multiple-value-bind (lo hi) (ss::storage-range hkey)
      (let* ((runs (ss::slot-runs (cx-layers cx) (cx-base cx) hkey lo hi))
             (m (reduce #'+ runs :key (lambda (r) (- (ss::run-j r) (ss::run-i r)))))
             (d (frontier-depth m)) (n 0)
             (before (if (cx-seed cx) (count-slots (cx-a-layers cx) (cx-base cx) hkey lo hi) 0)))
        (if (zerop m)
            (contract-done gx hkey nil 0 nil before)
            (with-levels-of (d)
              (multiple-value-bind (root lv)
                  (whole-root d (gx-st gx)
                              (lambda (push)
                                (setf n (ss:compose-range
                                         (or (shiftf runs nil) (ss::slot-runs (cx-layers cx) (cx-base cx) hkey lo hi))
                                         (lambda (sap off) (copy-sap sap (+ off 32) 32 key) (funcall push key 0 (slot-leaf sap off)))
                                         :drop-zero 64))))
                (contract-done gx hkey root n (and lv (>= n +region-min+) (cons d lv)) before))))))))

(defun contract-root (gx hkey)
  "The account HKEY's storage root (NIL: none): the seed's when no differing component touches
   it (`applyAll_agree_slot`); a seed region stepped (`step-region`); else rebuilt whole."
  (let* ((sd (cx-seed (gx-cx gx))) (h (and sd (ss:octets->int hkey)))
         (tops (and sd (gethash h (gx-slots gx)))) (wiped (and sd (gethash h (gx-wiped gx)))))
    (cond ((null sd) (whole-contract gx hkey))
          ((not (or tops wiped))
           (when (gx-fp gx) (fpart-merge (gx-fp gx) sd hkey :drop :copy))
           (seed-root sd hkey))
          (t (multiple-value-bind (d n off) (and (not wiped) (seed-region sd hkey))
               (or (and d (with-levels-of (d) (step-region gx hkey d n (read-levels (seed-sap sd "storage.frt") off d (storage-levels d)) tops)))
                   (whole-contract gx hkey)))))))

(defun account-leaf (gx push sap off)
  "The account record at SAP+OFF: its storage root, then its leaf (S1 deciding it is in)."
  (let* ((hkey (copy-sap sap off 32 (gx-hkey gx))) (sv (lambda (o w) (ss:sap-be sap (+ off o) w)))
         (root (contract-root gx hkey)))
    (when (ss:s1-included-p (funcall sv 56 8) (funcall sv 64 32) (funcall sv 96 32) (and root t)
                            (logtest 1 (funcall sv 52 4)))
      (funcall push hkey 0 (eita.mpt:account-leaf-value (minimal-be sap (+ off 56) 8) (minimal-be sap (+ off 64) 32)
                                                        (or root (eita.mpt:empty-root-bytes))
                                                        (copy-sap sap (+ off 96) 32 (octets 32))))
      (incf (gx-na gx)))))

(defun accounts-at-seed (cx lo hi)
  "The accounts in the state at the seed's block with hashed keys in [LO, HI): S1 over A's
   stack, a storage root the seed holds standing for storage."
  (let ((c 0) (key (octets 32)))
    (ss:compose-range
     (mapcar (lambda (s) (ss:snap-run s :accounts lo hi)) (append (cx-a-layers cx) (list (cx-base cx))))
     (lambda (sap off)
       (copy-sap sap off 32 key)
       (when (ss:s1-included-p (ss:sap-be sap (+ off 56) 8) (ss:sap-be sap (+ off 64) 32)
                                                  (ss:sap-be sap (+ off 96) 32) (and (seed-root (cx-seed cx) key) t)
                                                  (logtest 1 (ss:sap-be sap (+ off 52) 4)))
         (incf c))))
    c))

(defun group-dirty (gx)
  "The group's dirty account buckets (ascending) and, into GX, the dirty slots' first six
   nibbles per contract and the contracts a differing component wiped: every key a component
   of one stack and not the other holds (`applyAll_agree_acct`, `_slot`)."
  (let* ((cx (gx-cx gx)) (d (cx-d cx)) (buckets '()))
    (multiple-value-bind (lo hi) (ss:key-range (gx-g gx) 4 32)
      (dolist (s (cx-diff cx))
        (let ((r (ss:snap-run s :accounts lo hi)) (sap (ss:mapping-sap (ss:snap-acct s))))
          (loop for i from (ss::run-i r) below (ss::run-j r)
                for off = (+ ss::+header+ (* ss::+acct-rec-2+ i))
                do (push (ash (ss:sap-be sap off 4) (- (* 4 d) 32)) buckets)
                   (when (logtest ss::+flag-wiped+ (ss:sap-be sap (+ off 52) 4))
                     (setf (gethash (ss:sap-be sap off 32) (gx-wiped gx)) t)))))
      (flet ((k64 (k) (and k (concatenate 'octets k (octets 32)))))
        (ss:compose-range
         (mapcar (lambda (s) (ss:snap-run s :storage (k64 lo) (k64 hi))) (cx-diff cx))
         (lambda (sap off)
           (let ((h (ss:sap-be sap off 32)) (tp (ss:sap-be sap (+ off 32) 3)))
             (unless (eql tp (first (gethash h (gx-slots gx))))
               (unless (gethash h (gx-slots gx)) (push (ash (ss:sap-be sap off 4) (- (* 4 d) 32)) buckets))
               (push tp (gethash h (gx-slots gx)))))))))
    (remove-duplicates (sort buckets #'<))))

(defun bucket-runs (buckets)
  "Ascending BUCKETS as maximal runs of consecutive ones, (a . b): [a, b)."
  (let ((runs '()))
    (dolist (p buckets (nreverse runs))
      (if (and runs (= p (cdr (first runs)))) (incf (cdr (first runs))) (push (cons p (1+ p)) runs)))))

(defun group-pass (cx g)
  "Task G: the group's dirty account buckets (every one with no seed) rebuilt into the
   account level, the storage tries under them first. Returns the buckets rebuilt."
  (let* ((d (cx-d cx)) (sd (cx-seed cx)) (span (expt 16 (1- d)))
         (gx (make-gx :cx cx :g g :fp (and (cx-fo cx) (fpart-open (cx-fo cx) g sd))))
         (buckets (if sd (group-dirty gx) :all))
         (level (aref (cx-lv cx) d)) (bk (make-bucketer d level)))
    (dolist (run (if sd (bucket-runs buckets) (list (cons (* g span) (* (1+ g) span)))))
      (destructuring-bind (a . b) run
        (let ((lo (ss:int->octets (ash a (- 256 (* 4 d))) 32))
              (hi (and (< b (expt 16 d)) (ss:int->octets (ash b (- 256 (* 4 d))) 32))))
          (fill level 0 :start (* 32 a) :end (* 32 b))
          (when (gx-fp gx) (fpart-merge (gx-fp gx) sd lo :copy :stop))
          (when sd (decf (gx-na gx) (accounts-at-seed cx lo hi)))
          (ss:compose-accounts-2 (cx-layers cx) (cx-base cx) lo hi nil
                                                  (lambda (sap off n wiped) (declare (ignore n wiped)) (account-leaf gx (lambda (k o v) (bk-push bk k o v)) sap off))
                                                  :release (null sd))
          (bk-flush bk)
          (when (gx-fp gx) (fpart-merge (gx-fp gx) sd hi :drop :stop)))))
    (when (gx-fp gx) (fpart-close (gx-fp gx) sd))
    (sb-thread:with-mutex ((cx-lock cx)) (incf (cx-na cx) (gx-na gx)) (incf (cx-ns cx) (gx-ns gx)))
    buckets))

(defun check-pass (cx threads)
  "The root of CX's stack: (values root-bytes-or-:SPARSE n-accounts n-slots). At account
   depth 0 one serial stack build of the whole trie."
  (if (zerop (cx-d cx))
      (let* ((gx (make-gx :cx cx :g 0)) (st (make-stack-trie 0)))
        (ss:compose-accounts-2 (cx-layers cx) (cx-base cx) nil nil nil
                                                (lambda (sap off n wiped) (declare (ignore n wiped)) (account-leaf gx (lambda (k o v) (st-push st k o v)) sap off)))
        (values (st-root-bytes (st-finish st)) (gx-na gx) (gx-ns gx)))
      (let ((dirty (make-array 16)))
        (run-pool threads 16 (lambda (g) (setf (aref dirty g) (group-pass cx g))))
        (values (or (levels-root (cx-lv cx) (cx-d cx) (if (cx-seed cx) (reduce #'append dirty) :all))
                    (eita.mpt:empty-root-bytes))
                (+ (cx-na cx) (if (cx-seed cx) (getf (getf (seed-manifest (cx-seed cx)) :counts) :accounts) 0))
                (+ (cx-ns cx) (if (cx-seed cx) (getf (getf (seed-manifest (cx-seed cx)) :counts) :storage) 0))))))

;;; ------------------------------------------------------------ the state root

(defun manifest-root (m)
  "The :state-root of the manifest M, lower-case hex without 0x, or NIL."
  (let ((r (getf m :state-root)))
    (and r (string-downcase (if (and (> (length r) 1) (string-equal "0x" r :end2 2)) (subseq r 2) r)))))

(defun seed-cx (s ls from opened)
  "The pass from FROM = (frontier-dir composition): frontier-A, published for the stack
   COMPOSITION (its components beside S), over the stack S, LS (newest first). NIL (said) when
   it does not apply: the full pass. Components it opens go on OPENED (a cons cell)."
  (destructuring-bind (fdir comp) from
    (let ((sd nil))
      (handler-case
          (let* ((m (seed-manifest (setf sd (seed-open fdir))))
                 (state (make-pathname :directory (butlast (pathname-directory (ss:snap-dir s))) :name nil :type nil))
                 (comps (ss:parse-composition comp (getf m :block)))
                 (mine (mapcar #'ss:component-of (cons s (reverse ls))))
                 (a (mapcar (lambda (c) (or (find c (cons s ls) :key #'ss:component-of :test #'equal)
                                            (car (push (ss:snap-open (ss:component-path state c)) (car opened)))))
                            comps)))
            (unless (equal (first comps) (first mine)) (error "its stack is over another base"))
            (loop for c in comps for x in a
                  unless (equal c (ss:component-of x)) do (error "~A does not hold ~S" (ss:snap-dir x) c))
            (let ((top (ss:snap-manifest (car (last a)))) (mtop (ss:snap-manifest (or (first ls) s))))
              (unless (and (eq (getf m :kind) :frontier) (eql (getf m :block) (ss:snap-block (car (last a))))
                           (eql (getf m :chain-id) (getf mtop :chain-id))
                           (equal (manifest-root m) (manifest-root top)))
                (error "it is not the frontier of that stack's block and root")))
            (mapc #'ss:verify-fences (car opened))
            (let ((diff (append (remove-if (lambda (x) (member (ss:component-of x) comps :test #'equal)) ls)
                                (remove-if (lambda (x) (member (ss:component-of x) mine :test #'equal)) a)))
                  (d (getf m :account-depth)))
              (when (and (null diff) (eql (getf m :block) (ss:snap-block (or (first ls) s))))
                (frontier-read fdir))       ; the same stack: the resume self-check (§10)
              (format t "incremental: from ~A (block ~D), ~D differing components~%" fdir (getf m :block) (length diff))
              (make-cx :base s :layers ls :seed sd :a-layers (reverse (rest a)) :diff diff :d d
                       :lv (read-levels (seed-sap sd "accounts.frt") ss::+header+ d))))
        (error (e) (seed-close sd) (format t "incremental: not from ~A: ~A; the full pass~%" fdir e) nil)))))

(defun snapshot-root (dir &key (threads (ss:hardware-threads)) layers frontier from)
  "(values root-hex expected-hex n-accounts n-slots) for the snapshot at DIR, or with
   LAYERS (layer directories, oldest first) for the state of that stack over it (Lean
   `view`): no merged snapshot is written. Signals when a fence misplaces a sampled record
   (`verify-fences`: the pass reads the base in order, the replay through its fences).
   FRONTIER (a directory, frontier-N/): the check writes the stack's frontier there,
   published only when the root matches; a failure to write it changes no verdict. FROM
   (frontier-dir composition): from that seed (`seed-cx`)."
  (let* ((s (ss:snap-open dir))
         (ls (reverse (mapcar #'ss:snap-open layers)))   ; newest first
         (opened (list nil)) (cx nil))
    (labels ((full (d)                  ; every bucket dirty, no seed
               (ss:advise-sequential (ss:snap-acct s)) ; each range is a scan
               (ss:advise-sequential (ss:snap-slot-map s))
               (make-cx :base s :layers ls :d d :lv (make-levels d)))
             (pass (c)
               (when cx (when (cx-fo cx) (sb-ext:run-program "rm" (list "-rf" (fout-tmp (cx-fo cx))) :search t))
                     (seed-close (cx-seed cx)))
               (setf cx c (cx-fo cx) (and frontier (make-fout frontier (cx-d cx))))
               (multiple-value-bind (root na ns) (check-pass cx (max 1 threads))
                 (if (not (eq root :sparse)) (values root na ns)
                     (progn (format t "the account trie is not dense at depth ~D: rebuilt ~:[at depth 0~;by the full pass~]~%"
                                    (cx-d cx) (cx-seed cx))
                            (pass (full (if (cx-seed cx) (frontier-depth (reduce #'+ (cons s ls) :key #'ss:snap-n-accounts)) 0))))))))
      (unwind-protect
           (progn
             (mapc #'ss:verify-fences (cons s ls))
             (multiple-value-bind (root na ns)
                 (pass (or (and from (seed-cx s ls from opened))
                           (full (frontier-depth (reduce #'+ (cons s ls) :key #'ss:snap-n-accounts)))))
               (unless (or ls (cx-seed cx) (= ns (ss:snap-n-slots s)))
                 (error "~A: ~D storage records seen, manifest says ~D" dir ns (ss:snap-n-slots s)))
               (let* ((m (ss:snap-manifest (or (first ls) s))) (expected (manifest-root m)))
                 (when (and (cx-fo cx) expected (string-equal expected (eita.mpt:bytes->hex root)))
                   (handler-case (frontier-finish (cx-fo cx) (cx-lv cx) m na ns)
                     (error (e) (format t "frontier: not written: ~A~%" e))))
                 (values (eita.mpt:bytes->hex root) expected na ns))))
        (when (and cx (cx-fo cx)) (sb-ext:run-program "rm" (list "-rf" (fout-tmp (cx-fo cx))) :search t))
        (when cx (seed-close (cx-seed cx)))
        (mapc #'ss:snap-close (car opened))
        (mapc #'ss:snap-close ls)
        (ss:snap-close s)))))

(defun frontier-read (dir)
  "Read the frontier at DIR back and check it (the resume self-check, §10): every stored level
   is the one hashed from the level below (`levels-root`), every region gives its roots.dat
   root, roots.idx indexes roots.dat, and the account levels give the manifest's :state-root.
   Returns (values root-bytes manifest): the state root with no change applied."
  (let ((sd (seed-open dir)))
    (unwind-protect
         (labels ((int (f off n) (ss:sap-be (seed-sap sd f) (+ ss::+header+ off) n))
                  (levels-check (f off d)
                    (let* ((stored (read-levels (seed-sap sd f) off d)) (lv (make-levels d)))
                      (replace (aref lv d) (aref stored d))
                      (let ((r (levels-root lv d :all)))
                        (unless (and (typep r 'octets) (loop for k from 1 below d always (equalp (aref lv k) (aref stored k))))
                          (error "frontier ~A: ~A at ~D: a stored level is not hashed from the one below" dir f off))
                        r))))
           (let* ((m (seed-manifest sd)) (root (levels-check "accounts.frt" ss::+header+ (getf m :account-depth)))
                  (idx (make-array (ash 1 20) :initial-element 0)))
             (unless (string-equal (eita.mpt:bytes->hex root) (manifest-root m))
               (error "frontier ~A: the account levels give ~A, not the anchor's root" dir (eita.mpt:bytes->hex root)))
             (dotimes (i (seed-dir-n sd))
               (let ((haddr (copy-sap (seed-sap sd "storage.dir") (+ ss::+header+ (* 64 i)) 32 (octets 32))))
                 (unless (equalp (seed-root sd haddr)
                                 (levels-check "storage.frt" (int "storage.dir" (+ (* 64 i) 48) 8) (int "storage.dir" (+ (* 64 i) 32) 1)))
                   (error "frontier ~A: the region of ~A does not give its roots.dat root" dir (eita.mpt:bytes->hex haddr)))))
             (dotimes (r (seed-roots-n sd)) (incf (aref idx (ash (int "roots.dat" (* 64 r) 3) -4))))
             (loop with at = 0 for q below (ash 1 20)
                   do (unless (= at (aref (seed-idx sd) q)) (error "frontier ~A: roots.idx[~D] is wrong" dir q))
                      (incf at (aref idx q)))
             (values root m)))
      (seed-close sd))))

(defun exit-with-parent (pid)
  "A checker the replay spawned (--parent PID) lives only as long as the replay: once its
   parent is gone (it is reparented) it exits within a second, releasing its heap and
   threads. Portable (Linux and macOS): polls getppid."
  (sb-thread:make-thread
   (lambda () (loop (unless (= (sb-posix:getppid) pid) (sb-ext:exit :code 3 :abort t)) (sleep 1)))
   :name "parent watch"))

(defun main (args)
  (let* ((opts (loop for (o k) in '(("--parent" 1) ("--emit-frontier" 1) ("--from" 2))
                     collect (let ((p (position o args :test #'string=)))
                               (when p (prog1 (subseq args (1+ p) (+ p 1 k)) (setf args (append (subseq args 0 p) (nthcdr (+ p 1 k) args))))))))
         (dir (progn (when (first opts) (exit-with-parent (parse-integer (first (first opts))))) (first args)))
         (threads (find-if (lambda (a) (every #'digit-char-p a)) (rest args)))
         (layers (remove threads (rest args))))
    (unless dir (format t "usage: eita check-root [--parent PID] [--emit-frontier DIR] [--from FRONTIER-DIR COMPOSITION] <snap-dir> [<layer-dir> ...] [threads]~%") (sb-ext:quit :unix-status 2))
    (multiple-value-bind (root expected na ns)
        (apply #'snapshot-root dir :layers layers :frontier (first (second opts)) :from (third opts)
               (and threads (list :threads (parse-integer threads))))
      (format t "~&parsed ~D accounts, ~D slots (snapshot)~%" na ns)
      (format t "~&CL trie root : ~A~%" root)
      (when expected (format t "snapshot root: ~A~%" expected))
      (if (and expected (string-equal root expected))
          (progn (format t "MATCH~%") (sb-ext:quit :unix-status 0))
          (progn (format t "~A~%" (if expected "MISMATCH" "(no state root to compare)"))
                 (sb-ext:quit :unix-status 1))))))

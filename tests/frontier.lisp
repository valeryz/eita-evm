;;;; frontier.lisp — the frontier mirrors of lean/Evm/Trie/Frontier.lean (src/state/root.lisp:
;;;; `frontier-subref` = `subRef`, `dense-above-p` = `DenseAbove`, `assemble` = `assemble` over
;;;; `refAt`) against the trie (`eita.mpt:trie-root`, `eita.mpt:storage-root`), and over
;;;; snapshot v2's key ranges (`compose-range`) as blocks of writes arrive.
;;;;
;;;;   1. Random tries (random keys, and keys sharing long prefixes so that DenseAbove fails
;;;;      at some depth), 0..600 keys, depths 1..3: `dense-above-p` over the frontier's shape
;;;;      is Lean `DenseAbove` computed from the keys, and when it holds the root assembled
;;;;      over the frontier is the trie's root (Lean `patricialise_assemble`, stated there).
;;;;   2. One contract's storage trie in a v2 stack, between two other contracts: the
;;;;      frontier at depth 1 and 2, each entry the stack trie over `compose-range` of its key
;;;;      range (base and layers, tombstones and a wipe among them), assembles to the model's
;;;;      storage root. After each block (a layer) only the dirty prefixes are rebuilt and the
;;;;      clean ones kept (Lean `stepFrontier`, `frontierOK_update`): the result equals the
;;;;      frontier rebuilt from scratch, and assembles to the post-state's root.
;;;;
;;;;   3. A whole stack (base and a layer, 2,300 accounts) through `snapshot-root` with a
;;;;      frontier: published only on MATCH; read back (`frontier-read`) it gives the pass's
;;;;      root with no change applied, its regions (depths 1 and 2) their storage roots, its
;;;;      roots.dat the model's; a flipped byte of a level or a region is caught. The
;;;;      frontiers sit in <state>/frontiers/, here a symlink to another directory: staged,
;;;;      renamed and pruned (two newest kept) there, read back through the link, and an
;;;;      interrupted one removed at startup, with those above the run's start block.
;;;;   4. The incremental pass (`eita check-root --from`, Lean `Worker.step`) over stacks with a
;;;;      wipe, new contracts, tombstones and minor compactions: its root is the full pass's,
;;;;      its frontier reads back with the full pass's account levels and roots, chained and
;;;;      in --shadow; a frontier claiming a dirty layer gives a wrong root, never a match.
;;;;
;;;; Run: (eita.test:run-all :only '("frontier")), or (asdf:test-system "eita") for all suites.

(in-package #:eita.state.snapshot)

(defvar *frng* (sb-ext:seed-random-state 20261121))
(defvar *ffails* 0)
(defvar *roots-checked* 0)

(defun fcheck (what got want)
  (unless (equalp got want)
    (incf *ffails*)
    (when (<= *ffails* 20) (format t "FAIL ~S~%   got  ~S~%   want ~S~%" what got want))))

(defun f-oct< (a b) (dotimes (i (length a) nil) (cond ((< (aref a i) (aref b i)) (return t)) ((> (aref a i) (aref b i)) (return nil)))))
(defun top-nibbles (key d) (ash (octets->int key) (- (* 4 d) 256)))
(defun nibble (key j) (ldb (byte 4 (- 252 (* 4 j))) (octets->int key)))
(defun leaf-value (v) (eita.mpt:rlp-encode (eita.mpt:rlp-uint v)))

(defun frontier-of (d keyvals)
  "The depth-D frontier of KEYVALS ((key . value) sorted by key): a stack trie per prefix."
  (let ((refs (make-array (expt 16 d) :initial-element nil)) (st (eita.state.root:make-stack-trie d)))
    (loop with rest = keyvals
          for p below (expt 16 d)
          do (eita.state.root:st-reset st d)
             (loop while (and rest (= (top-nibbles (car (first rest)) d) p))
                   do (let ((kv (pop rest))) (eita.state.root:st-push st (car kv) 0 (cdr kv))))
             (setf (aref refs p) (eita.state.root:frontier-subref st)))
    refs))

(defun lean-dense-above (d keys)
  "Lean `DenseAbove d`, from its definition: every key, at every level j < d, has another key
   sharing its first j nibbles and differing in nibble j."
  (every (lambda (k)
           (loop for j below d
                 always (some (lambda (o) (and (= (top-nibbles o j) (top-nibbles k j)) (/= (nibble o j) (nibble k j))))
                              keys)))
         keys))

(defun assembled-root (d refs)
  (eita.mpt:%keccak (eita.mpt:rlp-encode (eita.state.root:assemble d refs))))

(defun random-keys (n)
  "N distinct 32-byte keys, some sharing a long prefix with an earlier one."
  (let ((keys '()) (seen (make-hash-table :test 'equalp)))
    (loop while (< (hash-table-count seen) n)
          do (let ((k (make-array 32 :element-type '(unsigned-byte 8))))
               (dotimes (i 32) (setf (aref k i) (random 256 *frng*)))
               (when (and keys (zerop (random 3 *frng*)))
                 (let ((src (nth (random (length keys) *frng*) keys)) (l (random 6 *frng*)))
                   (replace k src :end2 (floor l 2))
                   (when (oddp l)
                     (setf (aref k (floor l 2)) (logior (logand (aref src (floor l 2)) #xf0) (logand (aref k (floor l 2)) #x0f))))))
               (unless (gethash k seen) (setf (gethash k seen) t) (push k keys))))
    (sort keys #'f-oct<)))

(defun random-tries ()
  (dotimes (round 300)
    (let* ((n (if (< round 40) round (random 600 *frng*)))
           (keys (random-keys n))
           (kvs (mapcar (lambda (k) (cons k (leaf-value (1+ (random 1000 *frng*))))) keys)))
      (loop for d from 1 to 3
            do (let* ((refs (frontier-of d kvs)) (dense (eita.state.root:dense-above-p d refs)))
                 (fcheck (list :dense-above round n d) dense (lean-dense-above d keys))
                 (when (and dense keys)
                   (incf *roots-checked*)
                   (fcheck (list :assemble round n d) (assembled-root d refs) (eita.mpt:trie-root kvs))))))))

;;; 2. a contract's storage trie over a v2 stack

(defvar *fdir* (format nil "/tmp/test-frontier-~D/" (sb-posix:getpid)))
(defun fk (n width) (eita.mpt:%keccak (int->octets n width)))

(defun write-stack-2 (tmp n accounts &key parent)
  "ACCOUNTS: (addr flags balance slots [nonce, default 1]), SLOTS ((slot . value) ...); written
   in hashed order."
  (let ((w (make-writer tmp 1 n "0x00" :parent parent)))
    (dolist (a (sort (copy-list accounts) #'f-oct< :key (lambda (a) (fk (first a) 20))))
      (destructuring-bind (addr flags balance slots &optional (nonce 1)) a
        (dolist (kv (sort (copy-list slots) #'f-oct< :key (lambda (kv) (fk (car kv) 32))))
          (writer-slot w (fk addr 20) (fk (car kv) 32) (cdr kv)))
        (writer-account w (fk addr 20) addr flags nonce balance +empty-code-hash+)))
    (writer-finish w '())))

(defun range-frontier (d layers base ha &key (prefixes (loop for p below (expt 16 d) collect p)) refs)
  "The depth-D frontier of the storage trie of the account HA (32 octets) in the stack, at
   PREFIXES (the others kept from REFS): each entry the stack trie over `compose-range` of
   the prefix's key range, tombstones dropped."
  (let ((refs (if refs (copy-seq refs) (make-array (expt 16 d) :initial-element nil)))
        (st (eita.state.root:make-stack-trie d)) (key (make-array 32 :element-type '(unsigned-byte 8))))
    (dolist (p prefixes refs)
      (eita.state.root:st-reset st d)
      (multiple-value-bind (lo hi) (key-range (logior (ash (octets->int ha) (* 4 d)) p) (+ 256 (* 4 d)) 64)
        (compose-range (slot-runs layers base ha lo hi)
                       (lambda (sap off)
                         (dotimes (i 32) (setf (aref key i) (sb-sys:sap-ref-8 sap (+ off 32 i))))
                         (eita.state.root:st-push st key 0 (leaf-value (sap-be sap (+ off 64) 32))))
                       :drop-zero 64))
      (setf (aref refs p) (eita.state.root:frontier-subref st)))))

(defun storage-stack ()
  (sb-ext:run-program "rm" (list "-rf" *fdir*) :search t)
  (ensure-directories-exist *fdir*)
  (let* ((c #xC0FFEE) (ha (fk c 20)) (others '(#xB0B #xCAFE))
         (model (make-hash-table)) (open '()))
    (flet ((rand-slots (k) (remove-duplicates (loop repeat k collect (cons (random 3000 *frng*) (1+ (random 1000 *frng*))))
                                              :key #'car))
           (opened (path) (car (push (snap-open path) open))))
      (dolist (kv (rand-slots 700)) (setf (gethash (car kv) model) (cdr kv)))
      (let* ((tmp (snap-tmp-path *fdir* 100))
             (base (progn (write-stack-2 tmp 100 (cons (list c 0 5 (loop for k being the hash-keys of model using (hash-value v)
                                                                       collect (cons k v)))
                                                       (mapcar (lambda (o) (list o 0 1 (rand-slots 50))) others)))
                          (snap-publish *fdir* 100 tmp)
                          (opened (snap-path *fdir* 100))))
             (layers '()) (blk 100)
             (fronts (loop for d from 1 to 2 collect (range-frontier d '() base ha))))
        (flet ((check-step (tag)
                 (let ((want (eita.mpt:storage-root (loop for k being the hash-keys of model using (hash-value v) collect (cons k v)))))
                   (loop for d from 1 to 2 for refs in fronts
                         do (fcheck (list tag d :incremental-is-fresh) refs (range-frontier d layers base ha))
                            (when (eita.state.root:dense-above-p d refs)
                              (incf *roots-checked*)
                              (fcheck (list tag d :root) (assembled-root d refs) want))))))
          (check-step :base)
          (dotimes (b 8)
            ;; a block: writes to C (new slots, overwrites, deletions), a wipe in block 5,
            ;; and writes to the other contracts (their ranges must not leak into C's)
            (let* ((wipe (= b 5))
                   (writes (remove-duplicates
                            (append (rand-slots (1+ (random 40 *frng*)))
                                    (loop repeat (random 15 *frng*)
                                          collect (cons (let ((ks (loop for k being the hash-keys of model collect k)))
                                                          (if ks (nth (random (length ks) *frng*) ks) 0))
                                                        (if (zerop (random 2 *frng*)) 0 (1+ (random 9 *frng*))))))
                            :key #'car :from-end t))
                   (n (+ blk 10)) (tmp (layer-tmp-path *fdir* blk n)))
              (when wipe (clrhash model))
              (dolist (kv writes) (if (zerop (cdr kv)) (remhash (car kv) model) (setf (gethash (car kv) model) (cdr kv))))
              (write-stack-2 tmp n (cons (list c (if wipe +flag-wiped+ 0) 7 writes)
                                         (mapcar (lambda (o) (list o 0 2 (rand-slots 5))) others))
                             :parent blk)
              (snap-publish *fdir* n tmp :final (layer-path *fdir* blk n))
              (push (opened (layer-path *fdir* blk n)) layers)
              (setf blk n)
              ;; the step: the dirty prefixes rebuilt (all of them after a wipe), the rest kept
              (setf fronts
                    (loop for d from 1 to 2 for refs in fronts
                          collect (range-frontier d layers base ha :refs refs
                                                  :prefixes (if wipe
                                                                (loop for p below (expt 16 d) collect p)
                                                                (remove-duplicates
                                                                 (mapcar (lambda (kv) (top-nibbles (fk (car kv) 32) d)) writes))))))
              (check-step (list :block b))))))
      (mapc #'snap-close open))
    (sb-ext:run-program "rm" (list "-rf" *fdir*) :search t)))

;;; 3. the frontier the full pass writes (`eita check-root --emit-frontier`)

(defun file-data (path)
  (with-open-file (in path :element-type '(unsigned-byte 8))
    (let ((v (make-array (- (file-length in) +header+) :element-type '(unsigned-byte 8))))
      (file-position in +header+) (read-sequence v in) v)))

(defun flip-byte (path pos)
  (with-open-file (f path :direction :io :element-type '(unsigned-byte 8) :if-exists :overwrite)
    (file-position f pos)
    (let ((b (read-byte f))) (file-position f pos) (write-byte (logxor b 1) f))))

(defun whole-stack ()
  "A stack of 2,300 accounts (account depth 2) whose contracts get regions at depths 1 and 2:
   the frontier is published only on MATCH, reads back to the pass's root with no change
   applied (`frontier-read`), its roots are the model's storage roots, and a flipped byte of
   a level or a region is caught."
  (let* ((dir (format nil "/tmp/test-frontier-w-~D/" (sb-posix:getpid)))
         (env (sb-ext:posix-getenv "EITA_STATE_DIR")) (fdir nil) (final nil)
         (slots (make-hash-table)))
    (sb-ext:run-program "rm" (list "-rf" dir) :search t)
    (ensure-directories-exist (format nil "~Aelsewhere/" dir))
    (ensure-directories-exist (format nil "~Astate/" dir))
    (sb-posix:symlink (format nil "~Aelsewhere" dir) (format nil "~Astate/frontiers" dir))
    (sb-posix:setenv "EITA_STATE_DIR" (format nil "~Astate/" dir) 1)
    (setf fdir (namestring (eita.state::frontiers-dir)) final (format nil "~Afrontier-120/" fdir))
    (fcheck :frontiers-dir-resolved fdir (namestring (truename (format nil "~Aelsewhere/" dir))))
    (flet ((fill-slots (c n) (setf (gethash c slots) (loop for i from 1 to n collect (cons (* 7 i) (+ i 1000)))))
           (alist (c) (remove 0 (gethash c slots) :key #'cdr)))
      (fill-slots 10001 300) (fill-slots 10002 2500)
      (loop for c from 10003 to 10010 do (fill-slots c 5))
      (write-stack-2 (snap-tmp-path dir 100) 100
                     (append (loop for a from 1 to 2300 collect (list a 0 (+ a 1) '()))
                             (loop for c from 10001 to 10010 collect (list c 0 1 (alist c)))))
      (snap-publish dir 100 (snap-tmp-path dir 100))
      ;; the layer: overwrites and deletions in the d = 2 contract, a new contract, balances
      (let ((w2 (loop for i from 1 to 200 collect (cons (* 7 i) (if (< i 50) 0 (+ i 5000))))))
        (setf (gethash 10002 slots) (append w2 (nthcdr 200 (gethash 10002 slots))))
        (fill-slots 10011 200)
        (write-stack-2 (layer-tmp-path dir 100 120) 120
                       (append (loop for a from 1 to 30 collect (list a 0 (+ a 9) '()))
                               (list (list 10002 0 1 w2) (list 10011 0 1 (alist 10011))))
                       :parent 100))
      (snap-publish dir 120 (layer-tmp-path dir 100 120) :final (layer-path dir 100 120))
      (let* ((layer (namestring (layer-path dir 100 120)))
             (root (eita.state.root:snapshot-root (namestring (snap-path dir 100)) :layers (list layer) :threads 4 :frontier final)))
        (fcheck :frontier-mismatch-unpublished (list (probe-file final) (probe-file (format nil "~A.tmp-frontier-120/" fdir))) '(nil nil))
        (let ((m (read-manifest layer)))           ; the header root the stack was written for
          (setf (getf m :state-root) (format nil "0x~A" root))
          (with-open-file (f (merge-pathnames "MANIFEST.sexp" layer) :direction :output :if-exists :supersede)
            (let ((*print-pretty* nil) (*print-case* :downcase)) (prin1 m f))))
        (fcheck :frontier-root (eita.state.root:snapshot-root (namestring (snap-path dir 100)) :layers (list layer) :threads 4 :frontier final) root)
        (multiple-value-bind (r m) (eita.state.root:frontier-read final)
          (fcheck :frontier-read-root (eita.mpt:bytes->hex r) root)
          (fcheck :frontier-shape (list (getf m :account-depth) (getf (getf m :counts) :regions) (getf (getf m :counts) :roots)) '(2 3 11)))
        (let ((roots (file-data (format nil "~Aroots.dat" final))))
          (loop for c in '(10001 10002 10003 10011)
                do (let ((at (loop for i from 0 below (length roots) by 64
                                   when (equalp (subseq roots i (+ i 32)) (fk c 20)) return (+ i 32))))
                     (fcheck (list :frontier-storage-root c) (and at (subseq roots at (+ at 32))) (eita.mpt:storage-root (alist c))))))
        (let ((region (octets->int (file-data (format nil "~Astorage.dir" final)) 48 56)))   ; its offset in the file
          (loop for (file pos) in `(("accounts.frt" ,+header+) ("storage.frt" ,(+ region 7)))
                do (flip-byte (concatenate 'string final file) pos)
                   (fcheck (list :frontier-flip-caught file) (and (ignore-errors (eita.state.root:frontier-read final)) t) nil)
                   (flip-byte (concatenate 'string final file) pos)))
        (fcheck :frontier-read-restored (and (eita.state.root:frontier-read final) t) t)
        ;; two more anchors: the oldest is pruned, the two newest stay on the other side of the link
        (dolist (n '(121 122))
          (eita.state.root:snapshot-root (namestring (snap-path dir 100)) :layers (list layer) :threads 4
                                         :frontier (format nil "~Afrontier-~D/" fdir n)))
        (fcheck :frontiers-kept (sort (mapcar (lambda (p) (car (last (pathname-directory p))))
                                              (directory (format nil "~Astate/frontiers/*/" dir)))
                                      #'string<)
                '("frontier-121" "frontier-122"))
        (fcheck :frontier-read-through-link
                (eita.mpt:bytes->hex (eita.state.root:frontier-read (format nil "~Astate/frontiers/frontier-122/" dir))) root)
        (fcheck :frontiers-still-a-link (sb-posix:s-islnk (sb-posix:stat-mode (sb-posix:lstat (format nil "~Astate/frontiers" dir)))) t)
        ;; an interrupted frontier is removed at startup
        (ensure-directories-exist (format nil "~A.tmp-frontier-123/" fdir))
        (eita.state::drop-stale-rootouts!)
        (fcheck :frontier-interrupted-removed (probe-file (format nil "~A.tmp-frontier-123/" fdir)) nil)
        ;; a run starting at block 122 drops the frontiers at 122 and above (not its stack's)
        (eita.state::drop-stale-rootouts! 122)
        (fcheck :frontiers-above-start-removed (mapcar (lambda (p) (car (last (pathname-directory p))))
                                                       (directory (format nil "~Astate/frontiers/*/" dir)))
                '("frontier-121"))))
    (if env (sb-posix:setenv "EITA_STATE_DIR" env 1) (sb-posix:unsetenv "EITA_STATE_DIR"))
    (sb-ext:run-program "rm" (list "-rf" dir) :search t)))

;;; 4. the incremental pass (`eita check-root --from`)

(defun set-state-root (dir root)
  "Make ROOT (hex) the header root DIR's manifest was written for."
  (let ((m (read-manifest dir)))
    (setf (getf m :state-root) (format nil "0x~A" root))
    (with-open-file (f (merge-pathnames "MANIFEST.sexp" dir) :direction :output :if-exists :supersede)
      (let ((*print-pretty* nil) (*print-case* :downcase)) (prin1 m f)))))

(defun incremental-stack ()
  "A base and layers over it, with an anchor's frontier (block 120, the full pass's), then
   layers with a WIPE (a contract with a region), new contracts (one large enough for a
   region), tombstones, a storage emptied, an account deleted and an empty one marked: the
   incremental pass from frontier-120 gives the full pass's root at every later top, from
   layers composed by a minor compaction too (one straddling block 120); the frontier it
   publishes reads back (`frontier-read`), with the full pass's account levels and roots, and
   a chained step from it agrees again; --shadow runs both and compares the frontiers; and
   it refuses what it cannot decide: a frontier whose composition claims a dirty layer (the
   mutation: a wrong root, never a match) and a frontier not below the stack's top."
  (let* ((dir (format nil "/tmp/test-frontier-i-~D/" (sb-posix:getpid))) (fdir (format nil "~Afrontiers/" dir))
         (slots (make-hash-table)) (open '()))
    (sb-ext:run-program "rm" (list "-rf" dir) :search t)
    (ensure-directories-exist fdir)
    (labels ((fill-slots (c n &optional (k 7)) (setf (gethash c slots) (loop for i from 1 to n collect (cons (* k i) (+ i 1000)))))
             (alist (c) (remove 0 (gethash c slots) :key #'cdr))
             (overwrite (c writes)        ; the model's slots of C after WRITES
               (setf (gethash c slots) (append writes (remove-if (lambda (kv) (assoc (car kv) writes)) (gethash c slots)))))
             (layer (p n accounts)
               (write-stack-2 (layer-tmp-path dir p n) n accounts :parent p)
               (snap-publish dir n (layer-tmp-path dir p n) :final (layer-path dir p n))
               (namestring (layer-path dir p n)))
             (front (n) (format nil "~Afrontier-~D/" fdir n))
             (full (base layers &optional frontier)
               (eita.state.root:snapshot-root base :layers layers :threads 4 :frontier frontier))
             (check (tag base layers from)
               ;; the full pass's root is the header root; then the incremental pass decides
               (let ((root (full base layers)))
                 (set-state-root (car (last layers)) root)
                 (multiple-value-bind (r e na) (eita.state.root:snapshot-root base :layers layers :threads 4 :from from)
                   (fcheck (list tag :incremental-decides) (list r e na) (list root root nil)))
                 root)))
      (fill-slots 10001 300) (fill-slots 10002 2500) (fill-slots 10003 400)
      (loop for c from 10004 to 10010 do (fill-slots c 5))
      (write-stack-2 (snap-tmp-path dir 100) 100
                     (append (loop for a from 1 to 2300 collect (list a 0 (+ a 1) '()))
                             (loop for c from 10001 to 10010 collect (list c 0 1 (alist c)))))
      (snap-publish dir 100 (snap-tmp-path dir 100))
      (let* ((base (namestring (snap-path dir 100)))
             (l120 (let ((w (loop for i from 1 to 100 collect (cons (* 7 i) (+ i 2000)))))
                     (overwrite 10002 w)
                     (layer 100 120 (append (loop for a from 1 to 20 collect (list a 0 (+ a 9) '()))
                                            (list (list 10002 0 1 w))))))
             (root120 (full base (list l120))))
        ;; anchor 120: its full pass publishes frontier-120, naming its composition
        (set-state-root l120 root120)
        (full base (list l120) (front 120))
        (fcheck :anchor-frontier (getf (read-manifest (front 120)) :composition)
                (composition-string (mapcar (lambda (d) (component-of (car (push (snap-open d) open)))) (list base l120))))
        (let* ((w1 (loop for i from 1 to 60 collect (cons (* 7 i) (if (< i 20) 0 (+ i 3000)))))
               (w3 (list (cons 1 1) (cons 2 2)))
               (l130 (progn
                       (overwrite 10001 w1)
                       (setf (gethash 10003 slots) w3)                      ; the wipe
                       (fill-slots 10011 300 11) (setf (gethash 10012 slots) (list (cons 5 5) (cons 6 6)))
                       (layer 120 130 (list (list 10001 0 1 w1)
                                            (list 10003 +flag-wiped+ 1 w3)
                                            (list 10011 0 1 (alist 10011)) (list 10012 0 1 (alist 10012))
                                            (list 5 0 0 '() 0)              ; deleted
                                            (list 6 +flag-exists-empty+ 0 '() 0) ; empty, marked: kept
                                            (list 7 0 77 '())))))
               (l140 (let ((w2 (loop for i from 1 to 40 collect (cons (* 13 i) (+ i 4000))))
                           (w4 (mapcar (lambda (kv) (cons (car kv) 0)) (gethash 10004 slots))))
                       (overwrite 10002 w2) (overwrite 10004 w4)          ; 10004's storage emptied
                       (layer 130 140 (list (list 10002 0 1 w2) (list 10004 0 1 w4)
                                            (list 10003 0 1 (list (cons 3 3))) (list 8 0 88 '()))))))
          (overwrite 10003 (list (cons 3 3)))
          (check :one-layer base (list l120 l130) (front 120))
          (let ((root140 (check :two-layers base (list l120 l130 l140) (front 120))))
            ;; the incremental pass publishes frontier-140; the full pass's, elsewhere, to compare
            (multiple-value-bind (r e) (eita.state.root:snapshot-root base :layers (list l120 l130 l140) :threads 4
                                                                       :from (front 120) :frontier (front 140))
              (fcheck :incremental-publishes (list r e (and (probe-file (front 140)) t)) (list root140 root140 t)))
            (fcheck :incremental-frontier-reads-back (eita.mpt:bytes->hex (eita.state.root:frontier-read (front 140))) root140)
            (full base (list l120 l130 l140) (format nil "~Aelse/frontier-140/" dir))
            (dolist (f '("accounts.frt" "roots.dat" "roots.idx"))
              (fcheck (list :incremental-frontier-is-full f) (equalp (file-data (concatenate 'string (front 140) f))
                                                                     (file-data (format nil "~Aelse/frontier-140/~A" dir f)))
                      t))
            (flet ((counts (d) (let ((c (getf (read-manifest d) :counts))) (list (getf c :regions) (getf c :roots)))))
              ;; regions: 10001, 10002 (stepped), 10011 (new); none for the wiped 10003 (1 slot)
              (fcheck :incremental-counts (counts (front 140)) (counts (format nil "~Aelse/frontier-140/" dir)))
              (fcheck :incremental-regions (first (counts (front 140))) 3))
            ;; chained: from the incremental pass's own frontier
            (let ((l150 (layer 140 150 (list (list 10011 0 1 (list (cons 11 0) (cons 22 9))) (list 9 0 99 '())))))
              (check :chained base (list l120 l130 l140 l150) (front 140))
              ;; a minor compaction: l130 and l140 composed into one layer (new), and one that
              ;; straddles the anchor (l120 and l130: frontier-120's own layer inside it)
              (flet ((compose (p n ls)
                       (let ((ss (mapcar #'snap-open (reverse ls))))
                         (write-composed (layer-tmp-path dir p n) 1 n "0x00" ss nil :parent p)
                         (mapc #'snap-close ss)
                         (snap-publish dir n (layer-tmp-path dir p n) :final (layer-path dir p n))
                         (namestring (layer-path dir p n)))))
                (check :composed base (list l120 (compose 120 140 (list l130 l140)) l150) (front 120))
                (check :straddling base (list (compose 100 130 (list l120 l130)) l140 l150) (front 120)))
              ;; mutation: frontier-120 claiming l130 as its own misses l130's keys: a wrong root
              (let ((m (read-manifest (front 120))))
                (setf (getf m :composition) (concatenate 'string (getf m :composition) "+"
                                                         (composition-string (list (component-of (car (push (snap-open l130) open)))))))
                (with-open-file (f (merge-pathnames "MANIFEST.sexp" (front 120)) :direction :output :if-exists :supersede)
                  (let ((*print-pretty* nil) (*print-case* :downcase)) (prin1 m f)))
                (let ((out (with-output-to-string (*standard-output*)
                             (fcheck :mutation-full-decides
                                     (eita.state.root:snapshot-root base :layers (list l120 l130 l140) :threads 4 :from (front 120))
                                     root140))))
                  (fcheck :mutation-incremental-wrong (and (search "incremental root : " out)
                                                           (not (search (format nil "incremental root : ~A" root140) out)) t)
                          t)))
              ;; a frontier not below the top: not applicable, the full pass decides
              (let ((out (with-output-to-string (*standard-output*)
                           (fcheck :not-above-full-decides
                                   (eita.state.root:snapshot-root (namestring (snap-path dir 100)) :layers (list l120 l130 l140) :threads 4
                                                                  :from (format nil "~Aelse/frontier-140/" dir))
                                   root140))))
                (fcheck :not-above (and (search "incremental: not used" out) t) t))
              ;; --shadow: both passes, both roots, the frontiers compared file by file
              (let ((out (with-output-to-string (*standard-output*)
                           (eita.state.root:snapshot-root base :layers (list l120 l130 l140 l150) :threads 4
                                                          :from (front 140) :shadow t :frontier (front 150)))))
                (fcheck :shadow-agrees (and (search "agrees with the full pass" out) t) t)
                (fcheck :shadow-frontiers (and (search "accounts.frt same" out) (search "roots.dat same" out) (search "roots.idx same" out) t) t)
                (fcheck :shadow-scratch-removed (directory (format nil "~A.tmp-*/" fdir)) nil)))))))
    (mapc #'snap-close open)
    (sb-ext:run-program "rm" (list "-rf" dir) :search t)))

(random-tries)
(storage-stack)
(whole-stack)
(incremental-stack)
(fcheck :roots-checked (> *roots-checked* 100) t)
(format t "frontier: ~D assembled roots checked, ~D failures~%" *roots-checked* *ffails*)
(eita.test:finish :code (if (zerop *ffails*) 0 1))

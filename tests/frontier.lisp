;;;; frontier.lisp — the frontier mirrors of lean/Evm/Trie/Frontier.lean (src/state/root.lisp:
;;;; the `bucketer` = `buildFrontier` (`subRef` per prefix), `levels-root` = `Trie1.root` over
;;;; `refAt`, its :SPARSE = not `DenseAbove`) against the trie (`eita.mpt:trie-root`,
;;;; `eita.mpt:storage-root`), and over snapshot v2's key ranges (`compose-range`) as blocks of
;;;; writes arrive.
;;;;
;;;;   1. Random tries (random keys, and keys sharing long prefixes so that DenseAbove fails
;;;;      at some depth), 0..600 keys, depths 1..3: `levels-root` says :SPARSE exactly when
;;;;      Lean `DenseAbove` computed from the keys fails, and otherwise gives the trie's root
;;;;      (Lean `patricialise_assemble`, stated there).
;;;;   2. One contract's storage trie in a v2 stack, between two other contracts: the
;;;;      frontier at depth 1 and 2, each entry the stack trie over `compose-range` of its key
;;;;      range (base and layers, tombstones and a wipe among them), assembles to the model's
;;;;      storage root. After each block (a layer) only the dirty prefixes are rebuilt and the
;;;;      clean ones kept (Lean `stepFrontier`, `frontierOK_update`): the result equals the
;;;;      frontier rebuilt from scratch, and `levels-root` over the dirty prefixes only
;;;;      (`frontierOK_stepBy`, `Trie1.root_stepBy`) gives the post-state's root.
;;;;
;;;;   3. A whole stack (base and a layer, 2,300 accounts) through `snapshot-root` with a
;;;;      frontier: published only on MATCH; read back (`frontier-read`) it gives the pass's
;;;;      root with no change applied, its regions (depths 1 and 2) their storage roots, its
;;;;      roots.dat the model's; a flipped byte of a level or a region is caught. The
;;;;      frontiers sit in <state>/frontiers/, here a symlink to another directory: staged,
;;;;      renamed and pruned (two newest kept) there, read back through the link, and an
;;;;      interrupted one removed at startup.
;;;;   4. The incremental check (`snapshot-root :from`), differential: a stack of 3,000
;;;;      accounts and contracts at depths 1 and 2 checked in full at block A (its frontier
;;;;      written), then grown by layers (balances, new contracts, slot writes and deletions, a
;;;;      wipe, an account deleted) and a minor compaction that merges layers across A. Checked
;;;;      from A's frontier at each later anchor N: the root equals the full pass's, the model's
;;;;      (`eita.mpt:account-state-root`) and the manifest's; the frontier it writes has the
;;;;      full pass's account levels, roots.dat, roots.idx and counts, and its regions give
;;;;      their roots (`frontier-read`). A seed over another base, or a frontier of another
;;;;      block, is refused (the full pass).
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
  "The depth-D levels of KEYVALS ((key . value) sorted by key): the bucketer's frontier."
  (let* ((lv (eita.state.root:make-levels d)) (bk (eita.state.root:make-bucketer d (aref lv d))))
    (dolist (kv keyvals) (eita.state.root:bk-push bk (car kv) 0 (cdr kv)))
    (eita.state.root:bk-flush bk)
    lv))

(defun lean-dense-above (d keys)
  "Lean `DenseAbove d`, from its definition: every key, at every level j < d, has another key
   sharing its first j nibbles and differing in nibble j."
  (every (lambda (k)
           (loop for j below d
                 always (some (lambda (o) (and (= (top-nibbles o j) (top-nibbles k j)) (/= (nibble o j) (nibble k j))))
                              keys)))
         keys))

(defun assembled-root (d lv &optional (dirty :all))
  "`levels-root` over LV (a copy: the levels above D are recomputed): NIL, :SPARSE or a root."
  (eita.state.root:levels-root (map 'vector #'copy-seq lv) d dirty))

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
            do (let ((r (assembled-root d (frontier-of d kvs))))
                 (fcheck (list :dense-above round n d) (not (eq r :sparse)) (lean-dense-above d keys))
                 (when (and (typep r 'sequence) keys)
                   (incf *roots-checked*)
                   (fcheck (list :assemble round n d) r (eita.mpt:trie-root kvs))))))))

;;; 2. a contract's storage trie over a v2 stack

(defvar *fdir* (format nil "/tmp/test-frontier-~D/" (sb-posix:getpid)))
(defun fk (n width) (eita.mpt:%keccak (int->octets n width)))

(defun write-stack-2 (tmp n accounts &key parent (root "0x00"))
  "ACCOUNTS: (addr flags balance slots [nonce, default 1]), SLOTS ((slot . value) ...);
   written in hashed order."
  (let ((w (make-writer tmp 1 n root :parent parent)))
    (dolist (a (sort (copy-list accounts) #'f-oct< :key (lambda (a) (fk (first a) 20))))
      (destructuring-bind (addr flags balance slots &optional (nonce 1)) a
        (dolist (kv (sort (copy-list slots) #'f-oct< :key (lambda (kv) (fk (car kv) 32))))
          (writer-slot w (fk addr 20) (fk (car kv) 32) (cdr kv)))
        (writer-account w (fk addr 20) addr flags nonce balance +empty-code-hash+)))
    (writer-finish w '())))

(defun range-frontier (d layers base ha &key (prefixes (loop for p below (expt 16 d) collect p)) lv)
  "The depth-D levels of the storage trie of the account HA (32 octets) in the stack, the
   frontier rebuilt at PREFIXES (ascending; the other entries and the levels above kept from
   LV): the bucketer over `compose-range` of each prefix's key range, tombstones dropped."
  (let* ((lv (if lv (map 'vector #'copy-seq lv) (eita.state.root:make-levels d)))
         (bk (eita.state.root:make-bucketer d (aref lv d))) (key (make-array 32 :element-type '(unsigned-byte 8))))
    (dolist (p prefixes lv)
      (fill (aref lv d) 0 :start (* 32 p) :end (* 32 (1+ p)))
      (multiple-value-bind (lo hi) (key-range (logior (ash (octets->int ha) (* 4 d)) p) (+ 256 (* 4 d)) 64)
        (compose-range (slot-runs layers base ha lo hi)
                       (lambda (sap off)
                         (dotimes (i 32) (setf (aref key i) (sb-sys:sap-ref-8 sap (+ off 32 i))))
                         (eita.state.root:bk-push bk key 0 (leaf-value (sap-be sap (+ off 64) 32))))
                       :drop-zero 64))
      (eita.state.root:bk-flush bk))))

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
             (fronts (loop for d from 1 to 2 collect (range-frontier d '() base ha)))
             (dirties (list :all :all)))
        (flet ((check-step (tag)
                 ;; the stepped levels (only the branches above dirty prefixes recomputed) give the
                 ;; fresh frontier's root and levels; after :SPARSE the next step recomputes all
                 (let ((want (eita.mpt:storage-root (loop for k being the hash-keys of model using (hash-value v) collect (cons k v)))))
                   (loop for d from 1 to 2 for lv in fronts for dl on dirties
                         do (let ((fresh (range-frontier d layers base ha)))
                              (fcheck (list tag d :incremental-is-fresh) (aref lv d) (aref fresh d))
                              (let ((r (eita.state.root:levels-root lv d (car dl))) (rf (eita.state.root:levels-root fresh d :all)))
                                (fcheck (list tag d :stepped-root) r rf)
                                (if (eq r :sparse)
                                    (setf (car dl) :sparse)
                                    (progn (fcheck (list tag d :levels) lv fresh)
                                           (incf *roots-checked*)
                                           (fcheck (list tag d :root) r want)))))))))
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
              (setf dirties
                    (loop for d from 1 to 2 for was in dirties
                          collect (if (or wipe (eq was :sparse)) :all
                                      (sort (remove-duplicates (mapcar (lambda (kv) (top-nibbles (fk (car kv) 32) d)) writes)) #'<)))
                    fronts
                    (loop for d from 1 to 2 for lv in fronts for dirty in dirties
                          collect (range-frontier d layers base ha :lv lv
                                                  :prefixes (if (eq dirty :all) (loop for p below (expt 16 d) collect p) dirty))))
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
        (fcheck :frontier-interrupted-removed (probe-file (format nil "~A.tmp-frontier-123/" fdir)) nil)))
    (if env (sb-posix:setenv "EITA_STATE_DIR" env 1) (sb-posix:unsetenv "EITA_STATE_DIR"))
    (sb-ext:run-program "rm" (list "-rf" dir) :search t)))

;;; 4. the incremental check against the full pass (`snapshot-root :from`)

(defun incremental ()
  "A stack checked in full at block 120 (its frontier written), grown to 140 and 150 (with a
   wipe, a deleted account, a new contract, and layers merged across 120), checked from the
   previous frontier: the same root, counts and frontier as the full pass, the model's root."
  (let* ((dir (format nil "/tmp/test-frontier-i-~D/" (sb-posix:getpid)))
         (model (make-hash-table)) (open '()))
    (sb-ext:run-program "rm" (list "-rf" dir) :search t)
    (ensure-directories-exist dir)
    (labels ((acct (a) (or (gethash a model) (setf (gethash a model) (list 1 0 (make-hash-table)))))
             (apply-delta (delta)
               (dolist (e delta)
                 (destructuring-bind (addr flags balance slots &optional (nonce 1)) e
                   (if (and (zerop nonce) (zerop balance)) (remhash addr model)
                       (let ((m (acct addr)))
                         (when (logtest flags +flag-wiped+) (clrhash (third m)))
                         (setf (first m) nonce (second m) balance)
                         (dolist (kv slots) (if (zerop (cdr kv)) (remhash (car kv) (third m)) (setf (gethash (car kv) (third m)) (cdr kv)))))))))
             (model-root ()
               (format nil "0x~A" (eita.mpt:bytes->hex
                                   (eita.mpt:account-state-root
                                    (loop for a being the hash-keys of model using (hash-value m)
                                          collect (list a (first m) (second m) (loop for k being the hash-keys of (third m) using (hash-value v) collect (cons k v)) nil))))))
             (layer (p n delta)
               (apply-delta delta)
               (write-stack-2 (layer-tmp-path dir p n) n delta :parent p :root (model-root))
               (snap-publish dir n (layer-tmp-path dir p n) :final (layer-path dir p n))
               (namestring (layer-path dir p n)))
             (comp (paths) (let ((ss (mapcar #'snap-open paths)))
                             (prog1 (composition-string (mapcar #'component-of ss)) (mapc #'snap-close ss))))
             (slots (k from) (loop for i from 1 to k collect (cons (+ from (* 7 i)) (+ i 1000))))
             (check-at (tag base layers seed)
               ;; the full pass and the pass from SEED, each writing its frontier
               (let* ((full (format nil "~Afull/frontier-~D/" dir (snap-block (car (push (snap-open (car (last layers))) open)))))
                      (inc (format nil "~Ainc/~A" dir (subseq full (+ (length dir) 5)))))
                 (ensure-directories-exist (format nil "~Afull/" dir)) (ensure-directories-exist (format nil "~Ainc/" dir))
                 (let ((f (multiple-value-list (eita.state.root:snapshot-root base :layers layers :threads 3 :frontier full)))
                       (i (multiple-value-list (eita.state.root:snapshot-root base :layers layers :threads 3 :frontier inc :from seed))))
                   (fcheck (list tag :full-root) (first f) (subseq (model-root) 2))
                   (fcheck (list tag :full-match) (first f) (second f))
                   (fcheck (list tag :incremental-root-and-counts) i f)
                   (dolist (file '("accounts.frt" "roots.dat" "roots.idx"))
                     (fcheck (list tag :same-bytes file) (file-data (concatenate 'string inc file)) (file-data (concatenate 'string full file))))
                   (fcheck (list tag :same-counts) (getf (read-manifest inc) :counts) (getf (read-manifest full) :counts))
                   (fcheck (list tag :frontier-read) (eita.mpt:bytes->hex (eita.state.root:frontier-read inc)) (first f))
                   (incf *roots-checked*)
                   inc))))
      ;; the base: 3,000 accounts, contracts of 300, 2,500 and 150 slots (regions at depths 1, 2, 1), small ones
      (let ((base (append (loop for a from 1 to 3000 collect (list a 0 (+ a 1) '()))
                          (list (list 10001 0 1 (slots 300 0)) (list 10002 0 1 (slots 2500 0)) (list 10003 0 1 (slots 150 0)))
                          (loop for c from 10004 to 10010 collect (list c 0 1 (slots 5 c))))))
        (apply-delta base)
        (write-stack-2 (snap-tmp-path dir 100) 100 base :root (model-root))
        (snap-publish dir 100 (snap-tmp-path dir 100)))
      (let* ((b (namestring (snap-path dir 100)))
             (l1 (layer 100 110 (append (loop for a from 1 to 40 collect (list a 0 (+ a 50) '()))
                                        (list (list 10002 0 1 (slots 100 3))))))
             (l2 (layer 110 120 (list (list 10001 0 2 (mapcar (lambda (kv) (cons (car kv) 0)) (slots 20 0)))
                                      (list 10003 0 1 (slots 30 1)) (list 2999 0 7 '()))))
             (a-seed (progn (eita.state.root:snapshot-root b :layers (list l1 l2) :threads 2
                                                           :frontier (format nil "~Afull/frontier-120/" dir))
                            (list (format nil "~Afull/frontier-120/" dir) (comp (list b l1 l2)))))
             (l3 (layer 120 130 (append (loop for a from 500 to 520 collect (list a 0 9 '()))
                                        (list (list 10001 +flag-wiped+ 3 (slots 140 9))      ; wiped, rewritten
                                              (list 777 +flag-wiped+ 0 '() 0)               ; deleted
                                              (list 10011 0 1 (slots 200 5))                ; a new contract
                                              (list 10002 0 1 (append (slots 50 3) (mapcar (lambda (kv) (cons (car kv) 0)) (slots 30 0))))))))
             (l4 (layer 130 140 (list (list 10004 +flag-wiped+ 1 '()) (list 3001 0 5 '())
                                      (list 10003 0 1 (mapcar (lambda (kv) (cons (car kv) 0)) (slots 150 0))))))
             (l23 (let ((run (mapcar #'snap-open (list l3 l2))))
                    (setf open (append run open))
                    (write-composed (layer-tmp-path dir 110 130) 1 130 "0x00" run nil :parent 110)
                         (snap-publish dir 130 (layer-tmp-path dir 110 130) :final (layer-path dir 110 130))
                         (namestring (layer-path dir 110 130))))
             (s140 (check-at :n140 b (list l1 l23 l4) a-seed))
             (l5 (layer 140 150 (list (list 10002 0 1 (slots 10 11)) (list 42 0 1 '())))))
        ;; from the incremental frontier again; then seeds that do not apply: the full pass
        (check-at :n150 b (list l1 l23 l4 l5) (list s140 (comp (list b l1 l23 l4))))
        (fcheck :wrong-block-seed (eita.state.root:snapshot-root b :layers (list l1 l23 l4 l5) :threads 2
                                                                  :from (list s140 (comp (list b l1 l2))))
                (subseq (model-root) 2))
        (fcheck :missing-seed (eita.state.root:snapshot-root b :layers (list l1 l23 l4 l5) :threads 2
                                                              :from (list (format nil "~Anone/" dir) (comp (list b l1 l2))))
                (subseq (model-root) 2))))
    (mapc #'snap-close open)
    (sb-ext:run-program "rm" (list "-rf" dir) :search t)))

(random-tries)
(storage-stack)
(whole-stack)
(incremental)
(fcheck :roots-checked (> *roots-checked* 100) t)
(format t "frontier: ~D assembled roots checked, ~D failures~%" *roots-checked* *ffails*)
(eita.test:finish :code (if (zerop *ffails*) 0 1))

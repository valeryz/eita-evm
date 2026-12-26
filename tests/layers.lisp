;;;; test-layers.lisp — layered snapshots (src/state/snapshot.lisp) against the Lean model
;;;; (lean/Evm/Persist/Layered.lean), on random states.
;;;;
;;;; Run: (eita.test:run-all :only '("layers")), or (asdf:test-system "eita") for all suites.
;;;;
;;;; Each round: a random base (materialized: `mat`), 1-6 random FieldsCover layers, all
;;;; written by the writer (`make-writer`, hashed key order), then
;;;;   lookup  by hashed key (`view-account-h`, `view-slot-h`, `view-map-storage-h`) and by
;;;;           address with a frozen RAM layer above (`view-account`, `view-slot`,
;;;;           `view-has-storage-p`) = `mat (applyAll layers base)` computed here on hash tables;
;;;;   minor   the oldest run of layers composed into one (`write-composed` :parent): the
;;;;           view through the new stack is unchanged (Lean `compose_run_view`);
;;;;   major   base + all layers merged into a new base (`write-composed`): its records are
;;;;           exactly the model's materialized state (Lean `compaction_correct`);
;;;;   root    the layered root check (state/root.lisp over base + layers) equals the root
;;;;           of the compacted base, streamed here over its records;
;;;; with the persisted fences checked and mutants that must fail (see "rounds" below).
;;;; Addresses and slots come from small ranges so that collisions, wipes over earlier
;;;; writes, tombstones over base slots and empty-but-marked accounts all occur.

(in-package #:eita.state.snapshot)

(defvar *rng* (sb-ext:seed-random-state 20261026))
(defun rnd (n) (random n *rng*))
(defparameter +ec+ +empty-code-hash+)
(defparameter *codes* (list +ec+ (+ +ec+ 1) (+ +ec+ 2)))   ; fake codehashes: the root check takes them as given

;;; The model: accounts addr -> (nonce balance codehash mark); storage (addr . slot) -> v.
(defun model-copy (m) (let ((h (make-hash-table :test 'equal))) (maphash (lambda (k v) (setf (gethash k h) v)) m) h))

(defun rand-addr () (+ #x1000 (rnd 40)))
(defun rand-slot () (rnd 12))
(defun rand-fields ()
  (case (rnd 5)
    (0 (list 0 0 +ec+ nil))              ; deleted / empty
    (1 (list 0 0 +ec+ t))                ; empty but marked
    (t (list (rnd 3) (rnd 3) (nth (rnd 3) *codes*) (zerop (rnd 4))))))

(defun has-storage (sto addr)
  (loop for k being the hash-keys of sto using (hash-value v)
        thereis (and (= (car k) addr) (plusp v))))

(defun mat (acc sto)
  "Lean `mat`: the base the writer would produce."
  (let ((a (make-hash-table)) (s (make-hash-table :test 'equal)))
    (maphash (lambda (k v) (when (plusp v) (setf (gethash k s) v))) sto)
    (let ((addrs (remove-duplicates (append (loop for k being the hash-keys of acc collect k)
                                            (loop for k being the hash-keys of s collect (car k))))))
      (dolist (addr addrs)
        (let ((f (gethash addr acc)) (hs (has-storage s addr)))
          (if (null f)
              (when hs (setf (gethash addr a) (list 0 0 +ec+ t)))
              (destructuring-bind (n b c mark) f
                (when (s1-included-p n b c hs mark)
                  (setf (gethash addr a) (list n b c (and (zerop n) (zerop b) (= c +ec+))))))))))
    (values a s)))

(defun apply-delta (acc sto d)
  "Lean `apply`. D: list of (addr fields wiped slots)."
  (dolist (e d)
    (destructuring-bind (addr fields wiped slots) e
      (setf (gethash addr acc) fields)
      (when wiped
        (loop for k in (loop for k being the hash-keys of sto when (= (car k) addr) collect k)
              do (remhash k sto)))
      (dolist (kv slots) (setf (gethash (cons addr (car kv)) sto) (cdr kv))))))

(defun rand-delta ()
  (let ((addrs (remove-duplicates (loop repeat (1+ (rnd 12)) collect (rand-addr)))))
    (sort (mapcar (lambda (addr)
                    (list addr (rand-fields) (zerop (rnd 5))
                          (sort (remove-duplicates (loop repeat (rnd 5) collect (cons (rand-slot) (if (zerop (rnd 3)) 0 (1+ (rnd 9)))))
                                                   :key #'car)
                                #'< :key #'car)))
                  addrs)
          #'< :key #'first)))

(defvar *dir* (format nil "/tmp/test-layers-~D/" (sb-posix:getpid)))
(defvar *open* '() "Snaps opened this round (closed at its end).")
(defvar *slots* nil "Layers are opened with their filter over slots (`snap-open` :slots).")
(defun open-snap (path) (car (push (snap-open path :slots *slots*) *open*)))

(defvar *fails* 0)
(defun check (what got want)
  (unless (equalp got want)
    (incf *fails*)
    (when (<= *fails* 20) (format t "FAIL ~A~%   got  ~S~%   want ~S~%" what got want))))

(defun check-view (tag layers base acc sto)
  "The address-keyed reader (`mixed-mismatches`) agrees with the model everywhere."
  (check (list tag :view) (mixed-mismatches layers base acc sto) 0))

(defun gc-spares-frozen-layer ()
  "A frozen RAM layer whose layer-P-N/ the writer has published but not yet swapped into the
   stack: no resume point names it, and the replay's GC (prune-dumps!: run-gc pinned by
   live-components) must leave it (deleting it under the writer breaks the writer's rename)."
  (let ((dir (format nil "~Agc/" *dir*)))
    (ensure-directories-exist (merge-pathnames "layer-117-118/" dir))
    (let ((eita.state::*layers* (list (eita.state::make-ram-layer :block 118 :parent 117)))
          (eita.state::*base* nil) (eita.state::*pending-root* nil)
          (eita.state::*compacting-base* nil) (eita.state::*compactor-job* nil))
      (let ((*standard-output* (make-broadcast-stream)))
        (eita.state.recovery:run-gc dir :pinned (eita.state::live-components))))
    (check :gc-spares-frozen-layer (and (probe-file (merge-pathnames "layer-117-118/" dir)) t) t)))

(defun gc-over-a-pile ()
  "The view and GC over 2,000 single-block layers above a verified base (a queued root check
   held compaction off them): linear per component, not a rescan of the file list per chain
   step (cubic: minutes per GC). A wide layer-1500-1600 takes the chains past its 100
   single-block layers, which go."
  (let* ((anchors (list (list 500 t "h500") (list 1000 t "h1000")))
         (files (append (list (cons (list :base 500) :sealed) (cons (list :base 1000) :sealed)
                              (cons (list :layer 1500 1600) :sealed))
                        (loop for p from 1000 below 3000 collect (cons (list :layer p (1+ p)) :sealed))))
         (t0 (get-internal-real-time))
         (gone (eita.state.recovery:gc-files anchors files (eita.state.recovery:read-points anchors files)))
         (secs (/ (- (get-internal-real-time) t0) internal-time-units-per-second)))
    (check :gc-pile-victims gone (loop for p from 1500 below 1600 collect (list :layer p (1+ p))))
    (check :gc-pile-fast (< secs 5) t)))

(defun tip-freezes-stay-bounded ()
  "Every block a layer, as at the tip: a world over a base, each block's hot set frozen and
   written by the writer thread, `collect-written!` polled between blocks. The tables the
   written layers still hold never pass a quarter of the state budget plus one block's,
   and are dropped (cut loose) when it is reached. The hot-budget check sees a large hot
   set and not a small one. The stack's specials are set globally (the writer thread
   reads the global values) and restored, the hooks `back-world!` installs with them."
  (let* ((dir (format nil "~Atip/" *dir*))
         (old-env (sb-ext:posix-getenv "EITA_STATE_DIR"))
         (saved (list eita.state::*hot-budget-bytes* eita.state::*written* eita.state::*layers* eita.state::*base*
                      eita.state::*current-world* eita.state::*keep-zero-slots* eita.state::*fault-account-hook*
                      eita.state::*fault-slot-hook* eita.state::*storage-wipe-hook*))
         (world (eita.state:make-world))
         (most 0) (one 0) (drops 0) (dropped '()))
    (ensure-directories-exist dir)
    (sb-posix:setenv "EITA_STATE_DIR" dir 1)
    (setf eita.state::*hot-budget-bytes* (* 1024 1024) eita.state::*written* '()
          eita.state::*current-world* world)
    (unwind-protect
         (let ((*standard-output* (make-broadcast-stream)))
           (let ((tmp (snap-tmp-path dir 100)))
             (write-2 tmp 100 (list (list #x1000 (list 1 1 +ec+ nil) 0 (list (cons 1 1)))))
             (snap-publish dir 100 tmp))
           (eita.state::back-world! world (snap-open (snap-path dir 100)) '())
           (loop for b from 101 to 140
                 do (loop for a from 0 below 20
                          do (loop for k below 50
                                   do (eita.state::world-storage-set world (+ #x2000 a) (+ (* 1000 b) k) (1+ k))))
                    (let ((l (eita.state::freeze! world b "0x00")))
                      (setf one (max one (eita.state::ram-layer-bytes l))))
                    (eita.state::writer-drain!)
                    (let ((before (cdr eita.state::*written*)))
                      (eita.state::collect-written!)
                      (when (and before (null eita.state::*written*))
                        (incf drops) (setf dropped (append before dropped))))
                    (setf most (max most (or (car eita.state::*written*) 0)))))
      (eita.state::stop-background!)
      (mapc #'snap-close (remove-if-not #'snap-p (cons eita.state::*base* eita.state::*layers*)))
      ;; back-world! installed the snapshot hooks: the suites after this one run on plain worlds
      (destructuring-bind (budget written layers base cw kz fa fs sw) saved
        (setf eita.state::*hot-budget-bytes* budget eita.state::*written* written eita.state::*layers* layers
              eita.state::*base* base eita.state::*current-world* cw eita.state::*keep-zero-slots* kz
              eita.state::*fault-account-hook* fa eita.state::*fault-slot-hook* fs
              eita.state::*storage-wipe-hook* sw))
      (if old-env (sb-posix:setenv "EITA_STATE_DIR" old-env 1) (sb-posix:unsetenv "EITA_STATE_DIR")))
    (check :tip-one-block-measured (plusp one) t)
    (check :tip-written-bounded (<= most (+ (floor (* 1024 1024) 4) one)) t)
    (check :tip-written-dropped (plusp drops) t)
    (check :tip-dropped-tables-cut (every (lambda (l) (null (eita.state::ram-layer-accts l))) dropped) t)
    ;; the hot-budget check (replay thread only: bindings are fine): a hot set of 20,000
    ;; slots is over 1 MB, an empty one is not
    (let ((eita.state::*hot-budget-bytes* (* 1024 1024))
          (eita.state::*base* t) (eita.state::*layers* '())
          (w (eita.state:make-world)))
      (let ((eita.state::*current-world* w))
        (check :hot-budget-empty (eita.state:hot-over-budget-p 1000) nil)
        (loop for k below 20000 do (eita.state::world-storage-set w #x3000 k 1))
        (check :hot-budget-over (and (eita.state:hot-over-budget-p 1000) t) t)
        (check :hot-budget-only-every-1000 (eita.state:hot-over-budget-p 1001) nil)
        (multiple-value-bind (lisp native) (eita.state::acct-table-bytes (eita.state::world-accts w))
          ;; 20,000 slots: at least 65 bytes each in native memory, and the table's arrays in the heap
          (check :table-bytes-native (>= native (* 65 20000)) t)
          (check :table-bytes-lisp (plusp lisp) t))))))

(defun big-delta (k)
  "Every address in range, with slots: a layer that outweighs a one-account base (a major
   compaction is due over it). Block K's layer has one more slot per address than the one
   before: a base of the wrong block under a layer shows through the storage map."
  (loop for addr from #x1000 below (+ #x1000 40)
        collect (list addr (list 1 (+ k addr) +ec+ nil) nil
                      (loop for slot below (+ 12 (floor (- k 100) 10)) collect (cons slot (+ 1 k slot))))))

(defun rollback-discards-pending-base (sub)
  "A major compaction finished (snap-120 over base 100 and layers 110, 120) and waits for its
   own root check (SUB :due — not started; :running — a checker process in flight; :above —
   the rollback stays at M; :guard — the check passes after a rollback the pending base
   missed: `compaction-swap!` refuses it). A reorg rolls back to 115, below M = 120 (the Veil model
   CompactionDeepReorg, 17 steps): the pending base must go with the abandoned branch —
   its check stopped, snap-120 deleted, nothing waiting on it — so that compaction and GC
   resume, `finish-anchors!` returns, and a later pass of that check cannot install the old
   branch's snap-120 under the kept layers. At or above M it stays and swaps in as before.
   The stack's specials are set globally (`finish-anchors!` runs on a thread) and restored."
  (let* ((dir (format nil "~Areorg-~(~A~)/" *dir* sub))
         (old-env (sb-ext:posix-getenv "EITA_STATE_DIR"))
         (vars '(eita.state::*base* eita.state::*layers* eita.state::*compacting-base* eita.state::*base-check-due*
                 eita.state::*pending-root* eita.state::*anchor-queue* eita.state::*compactor* eita.state::*compactor-job*
                 eita.state::*compactor-result* eita.state::*retired* eita.state::*current-world*
                 eita.state::*keep-zero-slots* eita.state::*fault-account-hook* eita.state::*fault-slot-hook*
                 eita.state::*storage-wipe-hook*))
         (saved (mapcar #'symbol-value vars))
         (world (eita.state:make-world))
         (tag (list :reorg sub))
         (proc nil))
    (delete-tree dir)
    (ensure-directories-exist dir)
    (sb-posix:setenv "EITA_STATE_DIR" dir 1)
    (unwind-protect
         (let ((*dir* dir) (*open* '())
               (acc (make-hash-table)) (sto (make-hash-table :test 'equal)))
           (apply-delta acc sto (list (list #x1000 (list 1 1 +ec+ nil) nil (list (cons 1 1)))))
           (let* ((base (write-base 100 acc sto))
                  (models '()) (layers '()))
             (loop for (p n) in '((100 110) (110 120) (120 130))
                   for d = (big-delta n)
                   do (apply-delta acc sto d)
                      (push (write-layer p n d) layers)
                      (push (cons n (cons (model-copy acc) (model-copy sto))) models))
             ;; snap-120 = base + layers 110, 120: the finished major compaction
             (let ((tmp (snap-tmp-path dir 120)))
               (write-composed tmp 1 120 "0x00" (rest layers) base)
               (snap-publish dir 120 tmp))
             (eita.state::back-world! world base layers)
             (setf eita.state::*compacting-base* (snap-open (snap-path dir 120))
                   eita.state::*base-check-due* nil eita.state::*pending-root* nil eita.state::*anchor-queue* '()
                   eita.state::*compactor* nil eita.state::*compactor-job* nil eita.state::*compactor-result* nil
                   eita.state::*retired* '())
             (ecase sub
               ((:due :above :guard) (setf eita.state::*base-check-due* 120))
               (:running
                (setf proc (sb-ext:run-program "/bin/sleep" '("600") :wait nil)
                      eita.state::*pending-root*
                      (list 120 "0x00" proc (namestring (merge-pathnames "state-120.rootout" dir))
                            (list (list :base 120 "")) :base (get-universal-time)))))
             (let* ((target (if (eq sub :above) 125 115))
                    ;; :guard — the rollback is not seen by the pending base (as if a path
                    ;; bypassed `rollback-to!`'s discard): the swap itself must refuse it
                    (top (if (eq sub :guard)
                             (let ((cb (shiftf eita.state::*compacting-base* nil)))
                               (prog1 (eita.state::rollback-to! world target)
                                 (setf eita.state::*compacting-base* cb)))
                             (eita.state::rollback-to! world target)))
                    (m (if (eq sub :above) 120 110))
                    (model (cdr (assoc m models))))
               (check (list tag :top) top m)
               (if (eq sub :above)
                   ;; at or above M: the pending base stays, its check goes on, the swap installs it
                   (progn
                     (check (list tag :pending-kept) (and eita.state::*compacting-base* (snap-block eita.state::*compacting-base*)) 120)
                     (check (list tag :check-due-kept) eita.state::*base-check-due* 120)
                     (eita.state::compaction-swap! 120)
                     (check (list tag :base-is-120) (snap-block eita.state::*base*) 120))
                   (progn
                     (when (eq sub :guard)
                       (check (list tag :swap-refused) (eita.state::compaction-swap! 120) nil))
                     (check (list tag :pending-discarded) eita.state::*compacting-base* nil)
                     (check (list tag :check-due-cleared) eita.state::*base-check-due* nil)
                     (check (list tag :root-check-stopped) eita.state::*pending-root* nil)
                     (when proc (check (list tag :checker-dead) (sb-ext:process-alive-p proc) nil))
                     (check (list tag :snap-120-deleted) (probe-file (snap-path dir 120)) nil)
                     ;; the old check passing later must not install snap-120
                     (let ((s eita.state::*compacting-base*))
                       (when s (eita.state::compaction-swap! 120)))
                     (check (list tag :base-still-100) (snap-block eita.state::*base*) 100)
                     ;; no stall: a bounded run's end returns, a compaction starts again
                     (let ((th (sb-thread:make-thread (lambda () (handler-case (progn (eita.state::finish-anchors! 115) :returned)
                                                                (error (e) (list :error (princ-to-string e))))))))
                       (let ((r (sb-thread:join-thread th :timeout 20 :default :timeout)))
                         (when (eq r :timeout) (sb-thread:terminate-thread th) (sb-thread:join-thread th :default nil))
                         (check (list tag :finish-anchors-returns) r :returned)))
                     (when proc (ignore-errors (sb-ext:process-kill proc 9)) (sb-ext:process-wait proc))
                     (setf eita.state::*pending-root* nil)
                     (unless eita.state::*compacting-base*
                       (eita.state::compaction-step! 1000 nil)
                       (check (list tag :compaction-restarts) (and eita.state::*compactor* t) t)
                       (when eita.state::*compactor*
                         (sb-thread:join-thread eita.state::*compactor* :default nil)
                         (check (list tag :compacted-to-110) (eita.state::compaction-step! 1000 nil) 110)
                         (check-base (list tag :compacted-110) eita.state::*compacting-base* (car model) (cdr model))
                         (snap-close (shiftf eita.state::*compacting-base* nil))))))
               (check-view (list tag :view) eita.state::*layers* eita.state::*base* (car model) (cdr model))
               (mapc #'snap-close eita.state::*retired*)
               (mapc #'snap-close (remove-if-not #'snap-p (cons eita.state::*base* eita.state::*layers*)))
               (when (and eita.state::*compacting-base* (not (eq sub :above))) (snap-close eita.state::*compacting-base*)))))
      (when (and proc (sb-ext:process-alive-p proc)) (ignore-errors (sb-ext:process-kill proc 9)) (sb-ext:process-wait proc))
      (loop for v in vars for x in saved do (setf (symbol-value v) x))
      (if old-env (sb-posix:setenv "EITA_STATE_DIR" old-env 1) (sb-posix:unsetenv "EITA_STATE_DIR")))))

;;; A root check that read files which do not hash to their manifests gave no verdict
;;; (`root-check-finish!`): corruption is reported as such, naming the file, and never as
;;; the state-root mismatch an operator bisects.
(defun mismatch-over-corrupt-files (sub)
  "A finished root check of base 100 + layers 110, 120 printed another root than expected.
   SUB :intact — every file hashes to its manifest: the mismatch stands (the failed anchors
   line, the densify+bisect error). :disk — one byte of layer 110's storage.dat differs and
   stays so: a STATE-FILES-CORRUPT error naming the file, no anchors line. :cache and
   :cache-mismatch — the byte is right again once the pages are dropped (`snap-evict` wrapped
   to restore it: a bit flipped in a cached page cannot be made on demand): the check runs
   once more, here a stand-in for `eita check-root` that prints the expected root (the anchor
   passes) or the wrong one again (now over intact files: the mismatch stands). :base — the
   check was a compacted base's (snap-120) and its byte stays wrong: the base is discarded,
   the run goes on."
  (let* ((dir (format nil "~Acorrupt-~(~A~)/" *dir* sub))
         (old-env (sb-ext:posix-getenv "EITA_STATE_DIR"))
         (tag (list :corrupt sub)) (out (format nil "~Astate-120.rootout" dir))
         (evict #'snap-evict) (checker #'eita.state::snapshot-root-proc))
    (delete-tree dir)
    (ensure-directories-exist dir)
    (sb-posix:setenv "EITA_STATE_DIR" dir 1)
    (unwind-protect
         (let ((*dir* dir) (*open* '()) (acc (make-hash-table)) (sto (make-hash-table :test 'equal)))
           (apply-delta acc sto (list (list #x1000 (list 1 1 +ec+ nil) nil (list (cons 1 1)))))
           (let* ((base (write-base 100 acc sto))
                  (ls (loop for (p n) in '((100 110) (110 120)) collect (write-layer p n (big-delta n))))
                  (cb (when (eq sub :base)
                        (write-composed (snap-tmp-path dir 120) 1 120 "0x00" (reverse ls) base)
                        (snap-publish dir 120 (snap-tmp-path dir 120))
                        (snap-open (snap-path dir 120))))
                  (victim (or cb (first ls)))
                  (file (merge-pathnames "storage.dat" (snap-dir victim)))
                  (comps (mapcar #'component-of (if cb (list cb) (cons base ls))))
                  (flipped nil))
             (labels ((flip ()
                        (with-open-file (f file :direction :io :element-type '(unsigned-byte 8) :if-exists :overwrite)
                          (file-position f +header+)
                          (let ((b (read-byte f))) (file-position f +header+) (write-byte (logxor b 1) f)))
                        (setf flipped (not flipped)))
                      (checked (root)   ; a checker that has exited, its root line printed
                        (with-open-file (o out :direction :output :if-exists :supersede)
                          (format o "CL trie root : ~A~%" root))
                        (sb-ext:run-program "/bin/sh" '("-c" "exit 0")))
                      (finish ()
                        (handler-case (eita.state::root-check-finish! :force t) (error (e) e)))
                      (bisect-p (r) (and (typep r 'error) (search "densify+bisect" (princ-to-string r)) t)))
               (progv '(eita.state::*base* eita.state::*layers* eita.state::*retired* eita.state::*compacting-base*
                        eita.state::*base-check-due* eita.state::*anchor-queue* eita.state::*compactor*
                        eita.state::*compactor-job* eita.state::*compactor-result* eita.state::*last-good-anchor*
                        eita.state::*frontier-seed* eita.state::*pending-root*)
                   (list base (reverse ls) '() cb nil '() nil nil nil 100 nil
                         (list 120 "0x11" (checked "22") out comps (if cb :base :stack) (get-universal-time)))
                 (unless (eq sub :intact) (flip))
                 (when (member sub '(:cache :cache-mismatch))
                   (setf (fdefinition 'snap-evict) (lambda (s) (when flipped (flip)) (funcall evict s))
                         (fdefinition 'eita.state::snapshot-root-proc)
                         (lambda (&rest args) (declare (ignore args)) (checked (if (eq sub :cache) "11" "22")))))
                 (let ((r (finish)))
                   (ecase sub
                     (:intact
                      (check (list tag :bisect) (bisect-p r) t)
                      (check (list tag :failed-line) (mapcar #'fourth (eita.state::read-anchors)) '(nil)))
                     (:disk
                      (check (list tag :condition) (typep r 'eita.state::state-files-corrupt) t)
                      (check (list tag :names-the-file)
                             (and (typep r 'error) (search (format nil "~A: storage.dat has FNV" (snap-dir victim)) (princ-to-string r)) t) t)
                      (check (list tag :no-bisect) (bisect-p r) nil)
                      (check (list tag :no-line) (eita.state::read-anchors) nil)
                      (check (list tag :nothing-pending) eita.state::*pending-root* nil))
                     ((:cache :cache-mismatch)
                      (check (list tag :no-error) r nil)
                      (check (list tag :re-run) (and eita.state::*pending-root* (cdddr (cdr eita.state::*pending-root*)))
                             (list comps :stack (seventh eita.state::*pending-root*) t))
                      (check (list tag :no-line-yet) (eita.state::read-anchors) nil)
                      (let ((r2 (finish)))
                        (if (eq sub :cache)
                            (progn (check (list tag :passes) r2 t)
                                   (check (list tag :passed-line) (mapcar #'fourth (eita.state::read-anchors)) '(t))
                                   (check (list tag :last-good) eita.state::*last-good-anchor* 120))
                            (progn (check (list tag :second-mismatch-stands) (bisect-p r2) t)
                                   (check (list tag :failed-line) (mapcar #'fourth (eita.state::read-anchors)) '(nil))))))
                     (:base
                      (check (list tag :no-error) r nil)
                      (check (list tag :base-discarded) (list eita.state::*compacting-base* (probe-file (snap-path dir 120))) '(nil nil))
                      (check (list tag :no-line) (eita.state::read-anchors) nil)
                      (check (list tag :stack-kept) (snap-block eita.state::*base*) 100)))))))
           (mapc #'snap-close *open*))
      (setf (fdefinition 'snap-evict) evict (fdefinition 'eita.state::snapshot-root-proc) checker)
      (if old-env (sb-posix:setenv "EITA_STATE_DIR" old-env 1) (sb-posix:unsetenv "EITA_STATE_DIR")))))

;;; A compaction below a passed anchor: the anchor's recorded composition leaves the disk, its
;;; state does not (Lean `compose_run_view`, `compact_view`). The anchor is recorded again over
;;; the compacted components, so its frontier still seeds the next root check.
(defun frontier-survives-compaction ()
  (let* ((dir (format nil "~Areanchor/" *dir*))
         (old-env (sb-ext:posix-getenv "EITA_STATE_DIR")))
    (delete-tree dir)
    (ensure-directories-exist dir)
    (sb-posix:setenv "EITA_STATE_DIR" dir 1)
    (unwind-protect
         (let ((*dir* dir) (*open* '()) (eita.state::*frontier-seed* :unknown)
               (acc (make-hash-table)) (sto (make-hash-table :test 'equal)))
           (apply-delta acc sto (list (list #x1000 (list 1 1 +ec+ nil) nil (list (cons 1 1)))))
           (let* ((base (write-base 100 acc sto))
                  (ls (loop for (p n) in '((100 110) (110 120) (120 130))
                            collect (write-layer p n (big-delta n))))          ; oldest first
                  (comps (mapcar #'component-of (cons base ls)))
                  (tmp (layer-tmp-path dir 100 120)))
             (eita.state::append-anchor! (list 110 "0x1" "1" t (composition-string (subseq comps 0 2))))
             (eita.state::append-anchor! (list 130 "0x3" "3" t (composition-string comps)))
             (ensure-directories-exist (merge-pathnames "frontier-130/" (eita.state::frontiers-dir)))
             ;; the minor compaction of layers 110 and 120 (newest first), then the GC of its inputs
             (write-composed tmp 1 120 "0x00" (reverse (subseq ls 0 2)) nil :parent 100)
             (snap-publish dir 120 tmp :final (layer-path dir 100 120))
             (let ((l12 (component-of (open-snap (layer-path dir 100 120)))))
               (eita.state::reanchor-compositions! (subseq comps 1 3) l12)
               (eita.state::reanchor-compositions! (subseq comps 1 3) l12)   ; idempotent
               (dolist (s (subseq ls 0 2)) (delete-tree (snap-dir s)))
               (let ((re (list (first comps) l12 (fourth comps))))
                 (check :reanchor-130 (eita.state::anchor-compositions 130) (list comps re))
                 (check :reanchor-110-untouched (eita.state::anchor-compositions 110) (list (subseq comps 0 2)))
                 (check :reanchor-seed (eita.state::find-frontier-seed 130 (first comps)) (cons 130 re))
                 ;; a major compaction to 120: base and the merged layer become snap-120
                 (let ((b120 (list :base 120 "h120")))
                   (eita.state::reanchor-compositions! (subseq re 0 2) b120)
                   (check :reanchor-major (third (eita.state::anchor-compositions 130)) (list b120 (fourth comps)))))))
           (mapc #'snap-close *open*))
      (if old-env (sb-posix:setenv "EITA_STATE_DIR" old-env 1) (sb-posix:unsetenv "EITA_STATE_DIR")))))

;;; Minor compaction keeps a segment logarithmic (`minor-run`): each layer at least twice
;;; the bytes of the layers above it, whatever their sizes. First on layer sizes alone (the
;;; Base stack of 2026-12-21: 27 layers of 0.1-20 GB that the size-tiered rule never merged,
;;; then 20,000 single-block layers), then through `compaction-step!` on a real stack.

(defun fake-layer (bytes)
  (%make-snap :manifest (list :kind :layer :files (list (list "storage.dat" bytes "0")))))

(defun settle (stack)
  "STACK (layers oldest first) after every `minor-run` due: (values stack bytes-written)."
  (let ((written 0))
    (loop for run = (eita.state::minor-run stack)
          while run
          do (let ((b (reduce #'+ run :key #'eita.state::layer-bytes)))
               (incf written b)
               (setf stack (append (ldiff stack (last stack (length run))) (list (fake-layer b))))))
    (values stack written)))

(defun log-shaped-p (stack)
  (loop for (l . above) on stack
        always (or (null above) (>= (eita.state::layer-bytes l) (* 2 (reduce #'+ above :key #'eita.state::layer-bytes))))))

(defun logarithmic-segments ()
  (let* ((old (loop repeat 27 collect (fake-layer (floor (* 1e8 (expt 200 (/ (rnd 1000) 1000.0)))))))
         (old-bytes (reduce #'+ old :key #'eita.state::layer-bytes))
         (block-bytes 300000) (n 20000) (most 0) (written 0))
    (multiple-value-bind (stack w) (settle old)
      (check :log-old-shaped (log-shaped-p stack) t)
      (check :log-old-merged (<= (length stack) 6) t)
      (incf written w)
      (dotimes (i n)
        (multiple-value-bind (s w) (settle (append stack (list (fake-layer block-bytes))))
          (setf stack s most (max most (length s)))
          (incf written w)))
      (let ((total (+ old-bytes (* n block-bytes))))
        (check :log-shaped (log-shaped-p stack) t)
        (check :log-depth-bounded (<= most (+ 2 (log (/ total block-bytes) 3))) t)
        (format t "logarithmic segments: 27 old layers -> ~D after their first compaction; ~D single-block ~
                   layers on top: at most ~D layers, ~,1F bytes written per byte of the new layers~%"
                (length (settle old)) n most (/ (- written w) (* n block-bytes)))))))

(defun codes-dedup-at-scale ()
  "`codes-ascending` (write-codes' alist path) = the old remove-duplicates + sort on a small
   sample (the last occurrence kept), and 500k codes with duplicates in seconds at most, not
   the quadratic tens of minutes on SBCL 2.5.8 (the 2026-12-21 Base compaction)."
  (flet ((old (codes) (sort (remove-duplicates (copy-list codes) :key #'car :test #'=) #'< :key #'car))
         (sample (n m) (loop for i below n collect (cons (+ (ash 1 255) (rnd m)) i))))
    (dotimes (k 20)
      (let ((codes (sample (1+ (rnd 300)) 50)))
        (check (list :codes-ascending-sample k) (codes-ascending codes) (old codes))))
    (let* ((codes (sample 500000 250000))
           (t0 (get-internal-real-time)) (got (codes-ascending codes))
           (secs (/ (- (get-internal-real-time) t0) internal-time-units-per-second)))
      (check :codes-ascending-unique (length got)
             (let ((h (make-hash-table))) (dolist (c codes) (setf (gethash (car c) h) t)) (hash-table-count h)))
      (check :codes-ascending-sorted (loop for (a b) on got while b always (< (car a) (car b))) t)
      (check :codes-ascending-fast (< secs 10) t))))

(defun shallow-compaction ()
  "Base 100, single-block layers 101..160 (a delta each), a root check pending at 120 and the
   frontier at 110, compaction run to rest at block 160 (reorg window 64: horizon 96 —
   nothing to do) and at 220 (horizon 156): no composition crosses 110 or 120 or enters the
   window, every segment is log-shaped, the view is the model's. Then the check at 120 passes
   and its frontier is the seed: the layers up to 120 settle into one log-shaped segment."
  (let* ((dir (format nil "~Ashallow/" *dir*))
         (old-env (sb-ext:posix-getenv "EITA_STATE_DIR"))
         (vars '(eita.state::*base* eita.state::*layers* eita.state::*compacting-base* eita.state::*compactor*
                 eita.state::*compactor-job* eita.state::*compactor-result* eita.state::*retired*
                 eita.state::*frontier-seed* eita.state::*current-world* eita.state::*keep-zero-slots*
                 eita.state::*fault-account-hook* eita.state::*fault-slot-hook* eita.state::*storage-wipe-hook*))
         (saved (mapcar #'symbol-value vars)))
    (delete-tree dir)
    (ensure-directories-exist dir)
    (sb-posix:setenv "EITA_STATE_DIR" dir 1)
    (unwind-protect
         (let ((*dir* dir) (*open* '()) (acc (make-hash-table)) (sto (make-hash-table :test 'equal)))
           (apply-delta acc sto (mapcar (lambda (e) (list (first e) (second e) nil (remove 0 (fourth e) :key #'cdr))) (rand-delta)))
           ;; a base that outweighs eight times the layers: no major compaction here
           (loop for a from #x100000 below (+ #x100000 4000)
                 do (setf (gethash a acc) (list 1 1 +ec+ nil))
                    (dotimes (k 5) (setf (gethash (cons a k) sto) 1)))
           (multiple-value-bind (ma ms) (mat acc sto) (setf acc ma sto ms))
           (let ((base (write-base 100 acc sto)) (layers '()))
             (loop for p from 100 below 160
                   do (let ((d (rand-delta))) (apply-delta acc sto d) (push (write-layer p (1+ p) d) layers)))
             (eita.state::back-world! (eita.state:make-world) base layers)
             (setf eita.state::*compacting-base* nil eita.state::*compactor* nil eita.state::*compactor-job* nil
                   eita.state::*compactor-result* nil eita.state::*retired* '())
             (flet ((settle-at (n pending seed)
                      (setf eita.state::*frontier-seed* (list seed))
                      (let ((*standard-output* (make-broadcast-stream)))
                        (loop (eita.state::compaction-step! n pending)
                              (if eita.state::*compactor*
                                  (sb-thread:join-thread eita.state::*compactor* :default nil)
                                  (return)))))
                    (spans-p (l b) (< (snap-parent l) b (snap-block l)))
                    (segment (lo hi) (reverse (remove-if-not (lambda (l) (and (>= (snap-parent l) lo) (<= (snap-block l) hi)))
                                                             eita.state::*layers*))))
               (settle-at 160 '(120) 110)
               (check :shallow-window-untouched (length eita.state::*layers*) 60)
               (settle-at 220 '(120) 110)
               (let ((ls eita.state::*layers*))
                 (check :shallow-no-crossing (notany (lambda (l) (or (spans-p l 110) (spans-p l 120))) ls) t)
                 (check :shallow-window-kept (every (lambda (l) (or (<= (snap-block l) 156) (= (snap-parent l) (1- (snap-block l))))) ls) t)
                 (check :shallow-segments (every #'log-shaped-p (list (segment 100 110) (segment 110 120) (segment 120 156))) t)
                 (check :shallow-fewer (< (length ls) 30) t)
                 (check :shallow-no-major eita.state::*compacting-base* nil)
                 (check-view :shallow-view ls base acc sto))
               (settle-at 220 '() 120)
               (let ((ls eita.state::*layers*))
                 (check :shallow-below-120 (log-shaped-p (segment 100 120)) t)
                 (check :shallow-120-kept (notany (lambda (l) (spans-p l 120)) ls) t)
                 (format t "shallow compaction: 60 single-block layers -> ~D (~D below the window)~%"
                         (length ls) (count-if (lambda (l) (<= (snap-block l) 156)) ls))
                 (check-view :shallow-view-2 ls base acc sto)))
             (mapc #'snap-close eita.state::*retired*)
             (mapc #'snap-close (remove-if-not #'snap-p eita.state::*layers*))))
      (loop for v in vars for x in saved do (setf (symbol-value v) x))
      (if old-env (sb-posix:setenv "EITA_STATE_DIR" old-env 1) (sb-posix:unsetenv "EITA_STATE_DIR")))))

;;; ---------------------------------------------------------------- rounds
;;;
;;; The view by hashed key (`view-account-h`, `view-slot-h`, `view-map-storage-h`:
;;; `compose-range`, Lean `viewRange_acct` / `viewRange_slot`) and the major compaction
;;; (`write-composed`) equal the model; every fence read from a .fnc equals the one built over
;;; the file; the compacted base's state root, a stack trie streamed over its records in file
;;; order, equals the streaming root of the stack it was compacted from. Three mutants of the
;;; layers (their WIPED flags, their tombstones, their existence marks dropped) must each make
;;; some view differ from the model, and the writer must refuse records out of order or
;;; against S2 / S5.

(defvar *hk* (make-hash-table))
(defun hk (addr) (or (gethash addr *hk*) (setf (gethash addr *hk*) (eita.mpt:%keccak (int->octets addr 20)))))
(defvar *hs* (make-hash-table))
(defun hs (slot) (or (gethash slot *hs*) (setf (gethash slot *hs*) (eita.mpt:%keccak (int->octets slot 32)))))
(defun oct< (a b) (minusp (cmp-octets a b)))
(defun cmp-octets (a b) (dotimes (i (length a) 0) (cond ((< (aref a i) (aref b i)) (return -1)) ((> (aref a i) (aref b i)) (return 1)))))

(defun write-2 (tmp n entries &key parent (expect '(0 0)))
  "ENTRIES: (addr fields flags slots) in any order, SLOTS ((slot . value) ...): written in
   hashed order, each account's slots before it."
  (let ((w (make-writer tmp 1 n "0x00" :parent parent :expect expect)))
    (dolist (e (sort (copy-list entries) #'oct< :key (lambda (e) (hk (first e)))))
      (destructuring-bind (addr fields flags slots) e
        (dolist (kv (sort (copy-list slots) #'oct< :key (lambda (kv) (hs (car kv)))))
          (writer-slot w (hk addr) (hs (car kv)) (cdr kv)))
        (destructuring-bind (nonce balance codehash mark) fields
          (declare (ignore mark))
          (writer-account w (hk addr) addr flags nonce balance codehash))))
    (writer-finish w '())))

(defun write-base (n acc sto)
  (multiple-value-bind (ma ms) (mat acc sto)
    (let ((tmp (snap-tmp-path *dir* n)))
      (write-2 tmp n (loop for addr being the hash-keys of ma using (hash-value f)
                           collect (list addr f (if (fourth f) +flag-exists-empty+ 0)
                                         (loop for k being the hash-keys of ms using (hash-value v)
                                               when (= (car k) addr) collect (cons (cdr k) v))))
               :expect (list (hash-table-count ma) (hash-table-count ms)))
      (snap-publish *dir* n tmp)
      (open-snap (snap-path *dir* n)))))

(defun write-layer (p n d &key (mutant nil))
  "D as `rand-delta` gives it; MUTANT :wipe, :tombstone or :mark drops that from the layer."
  (let ((tmp (layer-tmp-path *dir* p n)))
    (write-2 tmp n (mapcar (lambda (e)
                             (destructuring-bind (addr fields wiped slots) e
                               (list addr fields
                                     (logior (if (and (fourth fields) (not (eq mutant :mark))) +flag-exists-empty+ 0)
                                             (if (and wiped (not (eq mutant :wipe))) +flag-wiped+ 0))
                                     (if (eq mutant :tombstone) (remove 0 slots :key #'cdr) slots))))
                           d)
             :parent p)
    (snap-publish *dir* n tmp :final (layer-path *dir* p n))
    (open-snap (layer-path *dir* p n))))

(defun view-mismatches (layers base acc sto)
  "How many of the view's answers by hashed key differ from the model (`mat`)."
  (let ((bad 0))
    (multiple-value-bind (ma ms) (mat acc sto)
      (loop for addr from #x1000 below (+ #x1000 40)
            do (multiple-value-bind (found a n b c flag) (view-account-h layers base (hk addr))
                 (unless (equalp (and found (list a n b c flag)) (let ((f (gethash addr ma))) (and f (cons addr f))))
                   (incf bad)))
               (loop for slot below 12
                     do (unless (= (view-slot-h layers base (hk addr) (hs slot)) (gethash (cons addr slot) ms 0))
                          (incf bad))
                        (unless (= (walk-slot layers base (hk addr) (hs slot)) (gethash (cons addr slot) ms 0))
                          (incf bad)))
               (let ((got '()))
                 (view-map-storage-h layers base (hk addr) (lambda (k v) (push (cons k v) got)))
                 (unless (equalp (nreverse got)
                                 (sort (loop for k being the hash-keys of ms using (hash-value v)
                                             when (= (car k) addr) collect (cons (hs (cdr k)) v))
                                       #'oct< :key #'car))
                   (incf bad)))))
    bad))

(defun walk-slot (layers base hkey hslot)
  "The unfiltered read: `compose-range` over the runs of every layer holding the account
   (`slot-runs`), up to the first that wiped it, then the base."
  (let ((v 0))
    (compose-range (slot-runs layers base hkey (concatenate '(simple-array (unsigned-byte 8) (*)) hkey hslot) :key)
                   (lambda (sap off) (setf v (sap-be sap (+ off 64) 32)))
                   :drop-zero 64)
    v))

(defun filter-complete-p (s)
  "No false negatives: every account record of the layer S, every one that WIPED, and every
   slot record (when its filter covers slots) passes S's filter."
  (and (every (lambda (a) (let ((h (int->octets (first a) 32)))
                            (and (maybe-holds-p s h)
                                 (or (not (logtest +flag-wiped+ (third a))) (maybe-holds-p s h +tag-wiped+)))))
              (records-of s :accounts))
       (every (lambda (r) (maybe-holds-p s (int->octets (first r) 32) +tag-slot+ (int->octets (second r) 32)))
              (records-of s :storage))))

(defun records-of (s table)
  "Every record of the snap S's TABLE, decoded, in file order (a one-source compose-range)."
  (let ((out '()))
    (compose-range (list (snap-run s table nil nil))
                   (lambda (sap off)
                     (push (if (eq table :accounts)
                               (list (sap-be sap off 32) (sap-be sap (+ off 32) 20) (sap-be sap (+ off 52) 4)
                                     (sap-be sap (+ off 56) 8) (sap-be sap (+ off 64) 32) (sap-be sap (+ off 96) 32))
                               (list (sap-be sap off 32) (sap-be sap (+ off 32) 32) (sap-be sap (+ off 64) 32)))
                           out)))
    (nreverse out)))

(defun check-base (tag s acc sto)
  (multiple-value-bind (ma ms) (mat acc sto)
    (check (list tag :accounts) (records-of s :accounts)
           (sort (loop for addr being the hash-keys of ma using (hash-value f)
                       collect (destructuring-bind (n b c e) f
                                 (list (octets->int (hk addr)) addr (if e +flag-exists-empty+ 0) n b c)))
                 #'< :key #'first))
    (check (list tag :storage) (records-of s :storage)
           (sort (loop for k being the hash-keys of ms using (hash-value v)
                       collect (list (octets->int (hk (car k))) (octets->int (hs (cdr k))) v))
                 (lambda (x y) (or (< (first x) (first y)) (and (= (first x) (first y)) (< (second x) (second y)))))))))

(defun fence-equal (a b)
  (or (and (null a) (null b))
      (and a b (= (fence-bit a) (fence-bit b)) (= (fence-r a) (fence-r b)) (equalp (fence-a a) (fence-a b))
           (= (if (fence-kids a) (hash-table-count (fence-kids a)) 0) (if (fence-kids b) (hash-table-count (fence-kids b)) 0))
           (or (null (fence-kids a))
               (loop for p being the hash-keys of (fence-kids a) using (hash-value k)
                     always (fence-equal k (gethash p (fence-kids b))))))))

(defun check-fences (tag s)
  "S's fences, read from its .fnc files, are the ones `build-fence` builds over its files."
  (check (list tag :acct-fence)
         (fence-equal (snap-acct-fence s) (build-fence (snap-acct s) +acct-rec-2+ 32 (snap-n-accounts s))) t)
  (check (list tag :slot-fence)
         (fence-equal (snap-slot-fence s) (build-fence (snap-slot-map s) +slot-rec-2+ 64 (snap-n-slots s))) t))

(defun check-advice (tag s)
  "Every mapping of the snap S is at rest MADV_RANDOM: recorded, held by the kernel
   (Linux: its smaps VmFlags show rr and not sr) and accepted again (madvise returns 0)."
  (dolist (m (list (snap-acct s) (snap-slot-map s) (snap-code-map s) (snap-code-idx s)))
    (check (list tag :advice) (mapping-advice m) +madv-random+)
    (with-open-file (in "/proc/self/smaps" :if-does-not-exist nil)
      (when in
        (let ((head (format nil "~(~8,'0X~)-" (sb-sys:sap-int (mapping-sap m)))))
          (loop for l = (read-line in nil) while l until (eql 0 (search head l)))
          (let ((flags (loop for l = (read-line in nil) while l
                             when (eql 0 (search "VmFlags:" l)) return (format nil "~A " l))))
            (check (list tag :vmflags flags) (list (and (search " rr " flags) t) (search " sr " flags)) '(t nil))))))
    (check (list tag :madvise) (advise m 0 (mapping-len m) +madv-random+) 0)))

(defun streamed-root (s)
  "The state root of the base S in one pass over its records: each account's slots (a
   contiguous run, in hslot order) streamed into its storage trie, the accounts (in hkey
   order) into the account trie. Codehashes are taken as given."
  (let ((st (eita.state.root:make-stack-trie)) (sst (eita.state.root:make-stack-trie))
        (slots (records-of s :storage)) (key (make-array 32 :element-type '(unsigned-byte 8))))
    (dolist (a (records-of s :accounts))
      (destructuring-bind (h addr flags nonce balance codehash) a
        (declare (ignore addr flags))
        (eita.state.root:st-reset sst 0)
        (loop while (and slots (= (first (first slots)) h))
              do (destructuring-bind (ha hsl v) (pop slots)
                   (declare (ignore ha))
                   (eita.state.root:st-push sst (int->octets hsl 32) 0 (eita.mpt:rlp-encode (eita.mpt:rlp-uint v)))))
        (replace key (int->octets h 32))
        (eita.state.root:st-push st key 0 (eita.mpt:account-leaf-value nonce balance
                                                                       (eita.state.root:st-root-bytes (eita.state.root:st-finish sst))
                                                                       (int->octets codehash 32)))))
    (eita.mpt:bytes->hex (eita.state.root:st-root-bytes (eita.state.root:st-finish st)))))

;;; The replay's reader over a version 2 stack: by address and slot (`view-account`,
;;; `view-slot`, `view-has-storage-p`), the hashes computed on demand, with a frozen RAM
;;; layer (keyed by address, as the world is) above the disk layers.

(defun ram-layer-of (d)
  "A frozen RAM layer holding the delta D (`rand-delta`'s shape; codehashes empty)."
  (let ((tb (eita.state::make-acct-table)))
    (dolist (e d)
      (destructuring-bind (addr (nonce balance codehash mark) wiped slots) e
        (declare (ignore codehash))
        (let ((a (eita.state::acct-table-intern tb addr)))
          (setf (eita.state::acct-nonce tb a) nonce (eita.state::acct-balance tb a) balance)
          (eita.state::acct-set-flag! tb a eita.state::+acct-faulted+)
          (when mark (eita.state::acct-set-flag! tb a eita.state::+acct-marked+))
          (when wiped (eita.state::acct-set-flag! tb a eita.state::+acct-wiped+))
          (dolist (kv slots) (eita.state::acct-slot-put! tb a (car kv) (cdr kv))))))
    (eita.state::make-ram-layer :block 999 :accts tb)))

(defun mixed-mismatches (layers base acc sto)
  "How many of the address-keyed reader's answers differ from the model (`mat`)."
  (let ((bad 0))
    (multiple-value-bind (ma ms) (mat acc sto)
      (loop for addr from #x1000 below (+ #x1000 40)
            do (multiple-value-bind (found n b c flag) (view-account layers base addr (lambda () (hk addr)) #'hs)
                 (unless (equalp (and found (list n b c flag)) (gethash addr ma)) (incf bad)))
               (loop for slot below 12
                     do (unless (= (view-slot layers base addr slot (lambda () (hk addr)) (hs slot)) (gethash (cons addr slot) ms 0))
                          (incf bad)))
               (unless (eq (view-has-storage-p layers base addr (hk addr) #'hs) (has-storage ms addr))
                 (incf bad))))
    bad))

(defvar *mutants-caught* (list :wipe 0 :tombstone 0 :mark 0))

(defun one-round (r &aux (*slots* (oddp r)))
  (mapc #'snap-close *open*)
  (setf *open* '())
  (delete-tree *dir*)
  (ensure-directories-exist *dir*)
  (let ((acc (make-hash-table)) (sto (make-hash-table :test 'equal)))
    (apply-delta acc sto (mapcar (lambda (e) (list (first e) (second e) nil (remove 0 (fourth e) :key #'cdr))) (rand-delta)))
    (multiple-value-bind (ma ms) (mat acc sto) (setf acc ma sto ms))
    (let* ((base (write-base 100 acc sto)) (deltas '()) (layers '()) (blk 100) (k (1+ (rnd 6)))
           (acc0 (model-copy acc)) (sto0 (model-copy sto)))
      (check-fences (list r :base) base)
      (check-advice (list r :base) base)
      (check (list r :base-view) (view-mismatches '() base acc sto) 0)
      (dotimes (i k)
        (let ((d (rand-delta)) (n (+ blk 10)))
          (apply-delta acc sto d)
          (push (cons blk d) deltas)
          (push (write-layer blk n d) layers)
          (setf blk n)))
      (dolist (l layers)
        (check-fences (list r :layer) l) (check-advice (list r :layer) l)
        (check (list r :filter-complete) (filter-complete-p l) t))
      (check (list r :stack-view k) (view-mismatches layers base acc sto) 0)
      (check (list r :stack-mixed k) (mixed-mismatches layers base acc sto) 0)
      (let ((d (mapcar (lambda (e) (list* (first e) (append (subseq (second e) 0 2) (list +ec+ (fourth (second e)))) (cddr e)))
                       (rand-delta)))
            (acc2 (model-copy acc)) (sto2 (model-copy sto)))
        (apply-delta acc2 sto2 d)
        (check (list r :ram-over-stack k) (mixed-mismatches (cons (ram-layer-of d) layers) base acc2 sto2) 0))
      ;; minor: the oldest run composed into one layer (Lean `compose_run_view`)
      (when (>= k 2)
        (let* ((j (+ 2 (rnd (1- k)))) (run (last layers j))
               (p (snap-parent (car (last run)))) (n (snap-block (first run)))
               (tmp (layer-tmp-path *dir* p n)) (fin (layer-path *dir* p n)))
          (write-composed tmp 1 n "0x00" run base :parent p)
          (snap-publish *dir* n tmp :final fin)
          (let ((stack (append (butlast layers j) (list (open-snap fin)))))
            (check-fences (list r :minor) (car (last stack)))
            (check (list r :minor j) (view-mismatches stack base acc sto) 0))))
      ;; the mutants: the same deltas with one rule dropped from the layers
      (dolist (mutant '(:wipe :tombstone :mark))
        (let ((ml (loop for (p . d) in deltas
                        collect (let ((*dir* (format nil "~Am-~(~A~)/" *dir* mutant)))
                                  (ensure-directories-exist *dir*)
                                  (write-layer p (+ p 10) d :mutant mutant)))))
          (when (plusp (view-mismatches ml base acc sto)) (incf (getf *mutants-caught* mutant)))))
      ;; major: everything into a new base
      (let ((tmp (snap-tmp-path *dir* blk)))
        (write-composed tmp 1 blk "0x00" layers base)
        (snap-publish *dir* blk tmp)
        (check-advice (list r :base-after-scan) base)   ; the compaction's scan put it back
        (let ((nb (open-snap (snap-path *dir* blk))))
          (check-base (list r :major) nb acc sto)
          (check-fences (list r :major) nb)
          (check (list r :major-view) (view-mismatches '() nb acc sto) 0)
          ;; the streaming root of the compacted base, and of the stack it was compacted from
          (check (list r :root-base) (eita.state.root:snapshot-root (snap-path *dir* blk) :threads 2) (streamed-root nb))
          (dolist (threads '(1 3))
            (check (list r :root-stack threads)
                   (eita.state.root:snapshot-root (snap-path *dir* 100) :threads threads
                                                 :layers (mapcar #'snap-dir (reverse layers)))
                   (streamed-root nb)))))
      ;; the base before the layers: compose-range over it alone is the model's base
      (check (list r :base-kept) (view-mismatches '() base acc0 sto0) 0))))

;;; The slot filter over a deep stack: a read probes the layers whose filter admits the slot
;;; or a wipe of its account, and answers what the unfiltered walk answers.

(defun probes (thunk)
  "The binary searches (`lower-bound`: a fence descent and a search in one table) THUNK makes."
  (let ((n 0))
    (sb-int:encapsulate 'lower-bound 'count (lambda (f &rest args) (incf n) (apply f args)))
    (unwind-protect (funcall thunk) (sb-int:unencapsulate 'lower-bound 'count))
    n))

(defun slot-reads (reader layers base)
  "READER over every slot of every address, those no layer or base holds among them."
  (loop for addr from #x1000 below (+ #x1000 40)
        sum (loop for slot below 24 sum (funcall reader layers base (hk addr) (hs slot)))))

(defun strip-wipes! (s)
  "A mutant filter for the layer S: its accounts and slots, not its WIPED accounts."
  (let ((f (snap-filter s)))
    (dotimes (i (mapping-len (filter-map f))) (setf (sb-sys:sap-ref-8 (mapping-sap (filter-map f)) i) 0))
    (dolist (a (records-of s :accounts))
      (multiple-value-call #'filter-probe f (key-hash +tag-account+ (int->octets (first a) 32)) t))
    (dolist (r (records-of s :storage))
      (multiple-value-call #'filter-probe f (key-hash +tag-slot+ (int->octets (first r) 32) (int->octets (second r) 32)) t))))

(defun deep-stack ()
  "64 single-block layers over a base, then eight of them composed into one (minor
   compaction): every layer's filter is complete, the view equals the model and the
   unfiltered walk (`view-mismatches`), and the filtered reads make a fraction of the walk's
   binary searches. A mutant filter without the WIPED accounts must read wrong values."
  (let ((*dir* (format nil "~Adeep/" *dir*)) (*open* '()) (*slots* t)
        (acc (make-hash-table)) (sto (make-hash-table :test 'equal)))
    (delete-tree *dir*)
    (ensure-directories-exist *dir*)
    (apply-delta acc sto (mapcar (lambda (e) (list (first e) (second e) nil (remove 0 (fourth e) :key #'cdr))) (rand-delta)))
    (multiple-value-bind (ma ms) (mat acc sto) (setf acc ma sto ms))
    (let ((base (write-base 100 acc sto)) (layers '()))
      (loop for p from 100 below 164
            do (let ((d (rand-delta))) (apply-delta acc sto d) (push (write-layer p (1+ p) d) layers)))
      (check :deep-complete (every #'filter-complete-p layers) t)
      (check :deep-view (view-mismatches layers base acc sto) 0)
      (let ((filtered (probes (lambda () (slot-reads #'view-slot-h layers base))))
            (walk (probes (lambda () (slot-reads #'walk-slot layers base)))))
        (format t "deep stack, 64 layers: ~D binary searches filtered, ~D unfiltered, ~D reads~%"
                filtered walk (* 40 24))
        (check :deep-fewer-probes (< (* 4 filtered) walk) t))
      (let* ((run (subseq layers 20 28)) (p (snap-parent (car (last run)))) (n (snap-block (first run)))
             (tmp (layer-tmp-path *dir* p n)) (fin (layer-path *dir* p n)))
        (write-composed tmp 1 n "0x00" run nil :parent p)
        (snap-publish *dir* n tmp :final fin)
        (let ((stack (append (subseq layers 0 20) (list (open-snap fin)) (nthcdr 28 layers))))
          (check :deep-compacted-complete (filter-complete-p (nth 20 stack)) t)
          (check :deep-compacted-view (view-mismatches stack base acc sto) 0)
          (mapc #'strip-wipes! (remove-if-not (lambda (l) (some (lambda (a) (logtest +flag-wiped+ (third a))) (records-of l :accounts)))
                                              stack))
          (check :deep-mutant-wipes-caught (plusp (view-mismatches stack base acc sto)) t))))
    (mapc #'snap-close *open*)
    (delete-tree *dir*)))

(defun fences-at-scale ()
  "Fences over enough records to have deep top levels and kids (a contract of 3,000 slots:
   its buckets exceed +fence-split+), written with EXPECT exact, four times too high (the
   top level subsampled), too low and absent (kids built from the records written): each
   equals the fence `build-fence` builds over the files, and finds every key and no other."
  (let ((dir (format nil "~Afences/" *dir*)) (n 20000)
        (keys (make-hash-table :test 'equalp)))
    (loop while (< (hash-table-count keys) n)
          do (let ((k (make-array 32 :element-type '(unsigned-byte 8))))
               (dotimes (i 32) (setf (aref k i) (rnd 256)))
               (setf (gethash k keys) t)))
    (let* ((accts (sort (loop for k being the hash-keys of keys collect k) #'oct<))
           (big (nth 777 accts))
           (slots (lambda (a) (if (eq a big) 3000 (if (zerop (rnd 4)) (rnd 3) 0))))
           (plan (mapcar (lambda (a) (cons a (sort (loop repeat (funcall slots a) collect (int->octets (rnd (ash 1 60)) 32)) #'oct<)))
                         accts))
           (ns (reduce #'+ plan :key (lambda (e) (length (remove-duplicates (cdr e) :test #'equalp))))))
      (dolist (expect (list (list n ns) (list (* 4 n) (* 4 ns)) (list 100 100) (list 0 0)))
        (delete-tree dir)
        (let ((w (make-writer dir 1 1 "0x00" :expect expect)))
          (dolist (e plan)
            (dolist (sl (remove-duplicates (cdr e) :test #'equalp)) (writer-slot w (car e) sl 1))
            (writer-account w (car e) 0 0 1 0 +ec+))
          (writer-finish w '()))
        (let ((s (snap-open dir)))
          (check-fences (list :fences-at-scale expect) s)
          (check (list :fences-at-scale expect :kids) (and (fence-kids (snap-slot-fence s)) t) t)
          (check (list :fences-at-scale expect :finds)
                 (loop for a in accts for i from 0
                       always (eql (find-record (snap-acct s) (snap-acct-fence s) (snap-n-accounts s) +acct-rec-2+ a 32) i))
                 t)
          (check (list :fences-at-scale expect :finds-slots)
                 (loop for (a . sls) in plan
                       always (loop for sl in sls
                                    always (find-record (snap-slot-map s) (snap-slot-fence s) (snap-n-slots s) +slot-rec-2+
                                                        (concatenate '(simple-array (unsigned-byte 8) (*)) a sl) 64)))
                 t)
          (check (list :fences-at-scale expect :absent)
                 (loop repeat 2000
                       never (let ((k (make-array 32 :element-type '(unsigned-byte 8))))
                               (dotimes (i 32) (setf (aref k i) (rnd 256)))
                               (and (not (gethash k keys))
                                    (find-record (snap-acct s) (snap-acct-fence s) (snap-n-accounts s) +acct-rec-2+ k 32))))
                 t)
          (snap-close s))))
    (delete-tree dir)))

(defun det-base (dir expect)
  "A base of 3,000 accounts with keys spread by an odd multiplier (no RNG, no hashing), every
   4th with 1-3 slots and the 8th with 3,000 (the storage fence gets kids): 4,500 slots, and
   two codes. Returns its manifest."
  (flet ((key (i) (int->octets (ldb (byte 256 0) (* (1+ i) #x9E3779B97F4A7C15F39CC0605CEDC8341082276BF3A27251F86C6A11D0C18E95)) 32)))
    (let ((w (make-writer dir 1 1 "0x00" :expect expect)))
      (dolist (e (sort (loop for i below 3000
                             collect (cons (key i) (sort (loop for j below (cond ((= i 7) 3000) ((zerop (mod i 4)) (1+ (mod i 3))) (t 0))
                                                               collect (key (+ 1000000 (* i 10000) j)))
                                                         #'oct<)))
                       #'oct< :key #'car)
               (writer-finish w (list (cons 1 (int->octets #x010203 3)) (cons 2 (int->octets #x0405060708090a0b0c 9)))))
        (dolist (sl (cdr e)) (writer-slot w (car e) sl 1))
        (writer-account w (car e) 0 0 1 0 +ec+)))))

(defun fences-wide ()
  "Fences across *FENCE-U32-LIMIT*. Below it the bytes are those the u32-only code (3d71aba)
   wrote: `det-base`'s content hash. With the limit lowered to 4,000 (the 3,000 accounts stay
   below it, the 4,500 slots cross it): a writer whose estimate gave the slots u32 entries
   refuses the 4,000th; written with the estimate exact, high or low (then built after the
   pass), the storage fence is u64 at its top, reads back from storage.fnc equal to the one
   `build-fence` builds, whose own file has the same bytes, finds every record, and leaves
   accounts.fnc as it was. The root gate's `verify-fences` passes on it and refuses it, as
   `snapshot-root` does, once its entries are truncated as a u32 store truncated them."
  (let ((dir (format nil "~Awide/" *dir*)) (fnc (format nil "~Awide.fnc" *dir*)))
    (flet ((fresh () (delete-tree dir))
           (refused (fn) (handler-case (progn (funcall fn) :passed) (error () :refused))))
      (fresh)
      (check :fences-below-limit (getf (det-base dir '(0 0)) :content-hash) "635932cd195b82f2")
      (let ((*fence-u32-limit* 4000))
        (fresh)
        (check :fences-u32-overflow (refused (lambda () (det-base dir '(3000 3000)))) :refused)
        (dolist (expect '((3000 4500) (12000 18000) (3000 4001)))
          (fresh)
          (let* ((files (getf (det-base dir expect) :files)) (s (snap-open dir)))
            (check-fences (list :fences-wide expect) s)
            (check (list :fences-wide expect :widths) (mapcar (lambda (f) (fence-wide-p (fence-a f))) (list (snap-acct-fence s) (snap-slot-fence s))) '(nil t))
            (check (list :fences-wide expect :bytes) (write-fence-file fnc 8 (build-fence (snap-slot-map s) +slot-rec-2+ 64 4500) 1 1)
                   (rest (assoc "storage.fnc" files :test #'string=)))
            (check (list :fences-wide expect :acct-fnc) (third (assoc "accounts.fnc" files :test #'string=)) "4c947f12cabac47c")
            (check (list :fences-wide expect :finds) (refused (lambda () (verify-fences s most-positive-fixnum))) :passed)
            (snap-close s)))
        (check :gate-good (refused (lambda () (eita.state.root:snapshot-root dir :threads 2))) :passed)
        (let* ((s (snap-open dir)) (f (snap-slot-fence s)))
          (map-into (fence-a f) (lambda (x) (mod x *fence-u32-limit*)) (fence-a f))
          (write-fence-file (merge-pathnames "storage.fnc" dir) 8 f 1 1)
          (snap-close s))
        (let ((s (snap-open dir)))
          (check :verify-fences-truncated (refused (lambda () (verify-fences s))) :refused)
          (snap-close s))
        (check :gate-truncated (refused (lambda () (eita.state.root:snapshot-root dir :threads 2))) :refused))
      (fresh) (delete-file fnc))))

(defun writer-refuses ()
  "The writer signals on keys out of order (S4), a slot without its account (S5) and a
   zero slot in a base (S2) or a field too wide for its bytes, and accepts a zero slot in a layer."
  (let ((dir (format nil "~Awriter/" *dir*)) (k1 (int->octets 1 32)) (k2 (int->octets 2 32)))
    (flet ((refuses (tag fn &key parent)
             (delete-tree dir)
             (let ((w (make-writer dir 1 1 "0x00" :parent parent)))
               (check (list :writer tag)
                      (handler-case (progn (funcall fn w) (writer-finish w '()) :accepted)
                        (error () :refused))
                      (if (eq tag :layer-tombstone) :accepted :refused)))))
      (refuses :account-order (lambda (w) (writer-account w k2 2 0 1 0 +ec+) (writer-account w k1 1 0 1 0 +ec+)))
      (refuses :account-duplicate (lambda (w) (writer-account w k1 1 0 1 0 +ec+) (writer-account w k1 1 0 1 0 +ec+)))
      (refuses :slot-order (lambda (w) (writer-slot w k1 k2 1) (writer-slot w k1 k1 1) (writer-account w k1 1 0 1 0 +ec+)))
      (refuses :slot-orphan (lambda (w) (writer-slot w k1 k1 1) (writer-account w k2 2 0 1 0 +ec+)))
      (refuses :slot-after-account (lambda (w) (writer-account w k1 1 0 1 0 +ec+) (writer-slot w k1 k1 1)))
      (refuses :base-zero-slot (lambda (w) (writer-slot w k1 k1 0) (writer-account w k1 1 0 1 0 +ec+)))
      (refuses :nonce-width (lambda (w) (writer-account w k1 1 0 (ash 1 64) 0 +ec+)))   ; never truncated
      (refuses :layer-tombstone (lambda (w) (writer-slot w k1 k1 0) (writer-account w k1 1 0 0 0 +ec+)) :parent 0))
    (delete-tree dir)))

(defun page-range-stays-inside ()
  "A release never names a page past the mapping (MADV_DONTNEED there zeroes another one)."
  (let ((pg (sb-posix:getpagesize)))
    (dolist (len (list 4096 pg (* 2 pg) (1+ pg) (+ 4096 88) (* 3 pg) (1- (* 3 pg))))
      (let ((top (* pg (ceiling len pg))))
        (dolist (end (list len (+ len 1) (+ len pg) (* 2 top)))
          (check (format nil "page-range ~D 0 ~D" len end)
                 (multiple-value-list (page-range len 0 end)) (list 0 top)))
        (check (format nil "page-range ~D inside" len)
               (multiple-value-list (page-range len (1+ pg) (1- len)))
               (list pg (* pg (floor (1- len) pg))))))))

(let ((rounds (if eita.test:*argument* (parse-integer eita.test:*argument*) 200)))
  (page-range-stays-inside)
  (dotimes (r rounds) (one-round r))
  (loop for (mutant n) on *mutants-caught* by #'cddr
        do (check (list :mutant-caught mutant) (plusp n) t))
  (format t "mutants caught (rounds): ~{~(~A~) ~D~^, ~}~%" *mutants-caught*)
  (deep-stack)
  (fences-at-scale)
  (fences-wide)
  (writer-refuses)
  (gc-spares-frozen-layer)
  (gc-over-a-pile)
  (tip-freezes-stay-bounded)
  (dolist (sub '(:due :running :above :guard)) (rollback-discards-pending-base sub))
  (dolist (sub '(:intact :disk :cache :cache-mismatch :base)) (mismatch-over-corrupt-files sub))
  (frontier-survives-compaction)
  (logarithmic-segments)
  (shallow-compaction)
  (codes-dedup-at-scale)
  (delete-tree *dir*)
  (format t "~D rounds, ~D failures~%" rounds *fails*)
  (eita.test:finish :code (if (zerop *fails*) 0 1)))

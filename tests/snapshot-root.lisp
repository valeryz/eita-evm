;;;; test-snapshot-root.lisp — proof-by-oracle for the streaming state root
;;;; (src/state/root.lisp) against the from-scratch trie (src/state/mpt.lisp).
;;;;
;;;;   1. stack trie == trie-root: random key sets (random 32-byte keys, and keys sharing
;;;;      long prefixes so extensions appear at every depth), every size 0..64 and some
;;;;      large ones, pushed in sorted order, with a base depth of 0 and 1.
;;;;   2. snapshot == account-state-root: random accounts (storage, code, empty ones)
;;;;      written as a base (hashed key order, `make-writer`, the address field zero as an
;;;;      import writes it) and checked with 1 and 4 threads — the parallel top-nibble path
;;;;      —, and a set whose hashed keys share the top nibble (the single-trie path).
;;;;      And `import-reth` over such a set streamed as rust/reth-export streams it: published
;;;;      with :root-checked under the right header root, quarantined under a wrong one.
;;;;
;;;; Run: (eita.test:run-all :only '("snapshot-root")), or (asdf:test-system "eita") for all suites.

(defpackage :eita.test.snapshot-root (:use :cl :eita.state.root))
(in-package :eita.test.snapshot-root)

(defvar *failures* 0)
(defvar *rng* (sb-ext:seed-random-state 20261025))

(defun check (ok what &rest args)
  (unless ok
    (incf *failures*)
    (format t "FAIL: ~?~%" what args)))

(defun random-key (prefix-of plen)
  "A random 32-byte key; with PREFIX-OF, its first PLEN nibbles are PREFIX-OF's."
  (let ((k (make-array 32 :element-type '(unsigned-byte 8))))
    (dotimes (i 32) (setf (aref k i) (random 256 *rng*)))
    (when prefix-of
      (dotimes (d plen)
        (let ((b (floor d 2)) (src (aref prefix-of (floor d 2))))
          (setf (aref k b) (if (evenp d)
                               (logior (logand (aref k b) #x0f) (logand src #xf0))
                               (logior (logand (aref k b) #xf0) (logand src #x0f)))))))
    k))

(defun random-keys (n)
  "N distinct keys; about half share a random-length prefix with an earlier one."
  (let ((keys '()) (seen (make-hash-table :test #'equalp)))
    (loop while (< (hash-table-count seen) n)
          do (let ((k (if (and keys (zerop (random 2 *rng*)))
                          (random-key (nth (random (length keys) *rng*) keys) (random 64 *rng*))
                          (random-key nil 0))))
               (unless (gethash k seen)
                 (setf (gethash k seen) t)
                 (push k keys))))
    keys))

(defun random-value ()
  (let ((v (make-array (1+ (random 40 *rng*)) :element-type '(unsigned-byte 8))))
    (dotimes (i (length v) v) (setf (aref v i) (random 256 *rng*)))))

(defun key< (a b) (loop for x across a for y across b do (cond ((< x y) (return t)) ((> x y) (return nil)))))

(defun stack-root (items base)
  "The streaming root over ITEMS ((key . value) ...), sorted here, pushed in order."
  (let ((st (make-stack-trie base)))
    (dolist (kv (sort (copy-list items) #'key< :key #'car))
      (st-push st (car kv) 0 (cdr kv)))
    (st-finish st)))

(defun oracle-stack-trie ()
  (format t "~&--- stack trie vs trie-root~%")
  (let ((cases 0))
    (dolist (n (append (loop for i from 0 to 64 collect i) '(100 500 2000 20000)))
      (dotimes (rep (if (< n 65) 20 2))
        (let* ((items (mapcar (lambda (k) (cons k (random-value))) (random-keys n)))
               (want (eita.mpt:trie-root items))
               (got (st-root-bytes (stack-root items 0))))
          (incf cases)
          (check (equalp want got) "n=~D rep=~D base 0: ~A vs ~A" n rep
                 (eita.mpt:bytes->hex want) (eita.mpt:bytes->hex got))
          ;; base 1: the subtrie of keys sharing a top nibble equals patricialise at depth
          ;; 1 — checked through the whole trie: keys with top nibble 0 (forced) plus one
          ;; with top nibble 1, root = branch[ref(sub0), ref(leaf1)]
          (when (plusp n)
            (let* ((sub (remove-duplicates
                         (mapcar (lambda (kv) (let ((k (copy-seq (car kv)))) (setf (aref k 0) (logand (aref k 0) #x0f)) (cons k (cdr kv))))
                                 items)
                         :key #'car :test #'equalp))
                   (other (cons (let ((k (random-key nil 0))) (setf (aref k 0) (logior #x10 (logand (aref k 0) #x0f))) k)
                                (random-value)))
                   (want (eita.mpt:trie-root (cons other sub)))
                   (sub-item (stack-root sub 1))
                   (leaf1 (stack-root (list other) 1))
                   (got (st-root-bytes
                         (eita.mpt::rlp-list* (append (list (eita.mpt::node-ref sub-item) (eita.mpt::node-ref leaf1))
                                                      (make-list 15 :initial-element eita.state.root::*empty-item*))))))
              (incf cases)
              (check (equalp want got) "n=~D rep=~D base 1: ~A vs ~A" (length sub) rep
                     (eita.mpt:bytes->hex want) (eita.mpt:bytes->hex got)))))))
    (format t "~D cases~%" cases)))

;;; ---------------------------------------------------------------- snapshots

(defun random-account (&key top-nibble)
  "An (addr nonce balance storage-alist code-bytes . exists-empty) account; with
   TOP-NIBBLE, keccak(addr) starts with that nibble."
  (let ((addr (loop for a = (random (expt 2 160) *rng*)
                    when (or (null top-nibble)
                             (= top-nibble (ash (aref (eita.mpt::%keccak (eita.mpt::int->be-bytes-fixed a 20)) 0) -4)))
                      return a))
        (kind (random 10 *rng*)))
    (case kind
      (0 (list addr 0 0 '() nil t))                                      ; empty, in the trie
      ((1 2 3) (list addr (random 1000 *rng*) (random (expt 2 100) *rng*) '() nil nil))
      (t (let* ((nslots (1+ (random (if (= kind 9) 3000 20) *rng*)))
                (slots (sort (remove-duplicates
                              (loop repeat nslots collect (if (zerop (random 2 *rng*)) (random 64 *rng*) (random (expt 2 256) *rng*)))
                              :test #'=)
                             #'<))
                (code (random-value)))
           (list addr (1+ (random 5 *rng*)) (random (expt 2 64) *rng*)
                 (mapcar (lambda (s) (cons s (if (zerop (random 2 *rng*)) (1+ (random 255 *rng*)) (1+ (random (expt 2 256) *rng*))))) slots)
                 code nil))))))

(defun write-snapshot (dir accounts)
  "ACCOUNTS as a base (`make-writer`), by hashed key, with the address field zero
   as an import from reth's hashed tables writes it."
  (let ((w (eita.state.snapshot:make-writer dir 1 7 "0x00")) (codes '()))
    (flet ((h (n width) (eita.mpt::%keccak (eita.mpt::int->be-bytes-fixed n width))))
      (dolist (a (sort (mapcar (lambda (a) (cons (h (first a) 20) a)) accounts) #'key< :key #'car))
        (destructuring-bind (hkey addr nonce balance storage code empty) a
          (declare (ignore addr))
          (dolist (kv (sort (mapcar (lambda (kv) (cons (h (car kv) 32) (cdr kv))) storage) #'key< :key #'car))
            (eita.state.snapshot:writer-slot w hkey (car kv) (cdr kv)))
          (let ((ch (if code (eita.state.snapshot:octets->int (eita.mpt::%keccak code)) eita.state.snapshot:+empty-code-hash+)))
            (when code (push (cons ch code) codes))
            (eita.state.snapshot:writer-account w hkey 0 (if empty 1 0) nonce balance ch)))))
    (eita.state.snapshot:writer-finish w codes)))

(defun oracle-snapshot (name accounts threads)
  (let* ((parent (format nil "/tmp/eita-test-snapshot-root-~D/" (sb-posix:getpid)))
         (dir (concatenate 'string parent "snap-7/"))
         (want (eita.mpt:bytes->hex
                (eita.mpt:account-state-root
                 (mapcar (lambda (a) (list (first a) (second a) (third a) (fourth a) (fifth a))) accounts)))))
    (write-snapshot dir accounts)
    (dolist (th threads)
      (multiple-value-bind (got expected na ns) (snapshot-root dir :threads th)
        (declare (ignore expected))
        (check (string= got want) "~A, ~D threads: ~A vs ~A" name th got want)
        (check (= na (length accounts)) "~A: ~D accounts in the snapshot, ~D given" name na (length accounts))
        (check (= ns (reduce #'+ accounts :key (lambda (a) (length (fourth a))))) "~A: ~D slots in the snapshot" name ns)
        (format t "~A: ~D accounts, ~D slots, ~D threads: ~A~%" name na ns th (if (string= got want) "ok" "MISMATCH"))))
    (sb-ext:run-program "rm" (list "-rf" parent) :search t)))

(defun oracle-snapshots ()
  (format t "~&--- snapshots vs account-state-root~%")
  (oracle-snapshot "empty" '() '(1))
  (oracle-snapshot "one" (list (random-account)) '(1 4))
  (oracle-snapshot "random" (loop repeat 500 collect (random-account)) '(1 4))
  (oracle-snapshot "wide" (loop repeat 9000 collect (random-account)) '(4))
  (oracle-snapshot "one top nibble" (loop repeat 40 collect (random-account :top-nibble 3)) '(1 4)))

;;; ---------------------------------------------------------------- import

(defun write-export-stream (path accounts root)
  "ACCOUNTS as rust/reth-export would stream them, header stateRoot ROOT (hex)."
  (with-open-file (o path :direction :output :element-type '(unsigned-byte 8) :if-exists :supersede)
    (flet ((int (n w) (write-sequence (eita.mpt::int->be-bytes-fixed n w) o))
           (tag (c) (write-byte (char-code c) o))
           (h (n w) (eita.mpt::%keccak (eita.mpt::int->be-bytes-fixed n w))))
      (write-sequence (map 'vector #'char-code "EITARETH") o)
      (int 1 4) (int 1 8) (int 7 8) (int 0 32) (int (parse-integer root :radix 16) 32)
      (int (length accounts) 8) (int 0 8) (int 4 2) (write-sequence (map 'vector #'char-code "test") o)
      (let ((codes '()) (ns 0))
        (dolist (a (sort (mapcar (lambda (a) (cons (h (first a) 20) a)) accounts) #'key< :key #'car))
          (destructuring-bind (hkey addr nonce balance storage code empty) a
            (declare (ignore addr))
            (dolist (kv (sort (mapcar (lambda (kv) (cons (h (car kv) 32) (cdr kv))) storage) #'key< :key #'car))
              (tag #\S) (write-sequence hkey o) (write-sequence (car kv) o) (int (cdr kv) 32) (incf ns))
            (let ((ch (if code (eita.mpt::%keccak code) (eita.mpt::int->be-bytes-fixed eita.state.snapshot:+empty-code-hash+ 32))))
              (when code (pushnew (cons ch code) codes :key #'car :test #'equalp))
              (tag #\A) (write-sequence hkey o) (int 0 20) (int (if empty 1 0) 4) (int nonce 8) (int balance 32)
              (write-sequence ch o))))
        (dolist (c (setf codes (sort codes #'key< :key #'car)))
          (tag #\C) (write-sequence (car c) o) (int (length (cdr c)) 4) (write-sequence (cdr c) o))
        (tag #\E) (int (length accounts) 8) (int ns 8) (int (length codes) 8)))))

(defun oracle-import ()
  "`import-reth` over a stream of random accounts: published and root-checked when the header
   root is the state's, quarantined in .tmp-snap-7/ when it is not."
  (format t "~&--- import-reth~%")
  (let* ((parent (format nil "/tmp/eita-test-import-~D/" (sb-posix:getpid)))
         (stream (concatenate 'string parent "s.stream"))
         (accounts (loop repeat 700 collect (random-account)))
         (want (eita.mpt:bytes->hex (eita.mpt:account-state-root
                                     (mapcar (lambda (a) (list (first a) (second a) (third a) (fourth a) (fifth a))) accounts)))))
    (ensure-directories-exist parent)
    (unwind-protect
         (progn
           (write-export-stream stream accounts want)
           (let ((dir (with-open-file (in stream :element-type '(unsigned-byte 8)) (import-reth parent in :threads 4))))
             (check dir "import: a matching root was not published")
             (check (and dir (getf (eita.state.snapshot:read-manifest dir) :root-checked)) "import: no :root-checked")
             (check (and dir (= (length (remove-duplicates (remove nil (mapcar #'fifth accounts)) :test #'equalp))
                                (getf (getf (eita.state.snapshot:read-manifest dir) :counts) :codes)))
                    "import: code count"))
           (sb-ext:run-program "rm" (list "-rf" (concatenate 'string parent "snap-7")) :search t)
           (write-export-stream stream accounts (concatenate 'string (if (char= (char want 0) #\0) "1" "0") (subseq want 1)))
           (check (null (with-open-file (in stream :element-type '(unsigned-byte 8)) (import-reth parent in :threads 4)))
                  "import: a wrong root was published")
           (check (and (probe-file (concatenate 'string parent ".tmp-snap-7/"))
                       (not (probe-file (concatenate 'string parent "snap-7/"))))
                  "import: a mismatch is not quarantined"))
      (sb-ext:run-program "rm" (list "-rf" parent) :search t))))

(defun main ()
  (oracle-stack-trie)
  (oracle-snapshots)
  (oracle-import)
  (format t "~%==============================~%")
  (if (zerop *failures*)
      (format t "ALL ORACLES PASS~%")
      (progn (format t "~D FAILURE(S)~%" *failures*)
             (eita.test:finish :code 1))))

(main)

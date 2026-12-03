;;;; arc-difftest.lisp — Arc transactions against recorded expected results.
;;;;
;;;; tests/data/arc-difftest.json holds synthetic scenarios with their expected outcome,
;;;; recorded from Arc's reference client (arc-node 6e76402, the mainnet chain spec): per
;;;; scenario the block env, a self-contained pre-state (every account and slot the recorded
;;;; run loaded), the transactions in JSON-RPC shape, every tx's status, gasUsed and logs, and
;;;; the post-state of every account it touched. The test contracts store each inner call's
;;;; success flag, RETURNDATASIZE and keccak(returndata) and the gas of warm/cold probes
;;;; (isBlocklisted, BALANCE) in storage, so return data and warmth are part of the compared
;;;; post-state.
;;;;
;;;; Each scenario runs on the replay's own path (the Arc chain-spec, `arc-block-setup`,
;;;; `run-evm-tx` per tx) and must agree exactly. The set: the frame-init hook's blocklist
;;;; reads in the caller's scope (`Stmt.chainCallVeto`, block 34,446,946), CallFrom's caller
;;;; gate and scope (`Evm.Arc.Spec.NativeCoin.callFromIntercepts`, `FrameHook.arcFrameInit`),
;;;; SystemAccounting's user calls (`Evm.Arc.Spec.BlockSystem.runGetGasValues`), a creating tx
;;;; refused at frame init (`topCreateVetoKeepsNonce`) and the pre-Zero7 target probe
;;;; (`frameInitWarmsTarget`). Run: (eita.test:run-all :only '("arc-difftest")).

(in-package #:eita.chain.arc)

(defvar *dt-fails* 0)

(defun dt-hex (s) (if (or (null s) (string= s "0x") (string= s "")) 0 (parse-integer s :start 2 :radix 16)))
(defun dt-bytes (s)
  (let* ((h (if (and s (> (length s) 1)) (subseq s 2) ""))
         (v (make-array (floor (length h) 2) :element-type '(unsigned-byte 8))))
    (dotimes (i (length v) v) (setf (aref v i) (parse-integer h :start (* 2 i) :end (+ 2 (* 2 i)) :radix 16)))))
(defun dt-val (obj key) (cdr (assoc key (cdr obj) :test #'string=)))
(defun dt-keys (obj) (mapcar #'car (cdr obj)))
(defun dt-num (x) (if (stringp x) (dt-hex x) x))
(defun dt-log-key (address topics data)
  (format nil "~(~40,'0x|~{~64,'0x~^,~}|~{~2,'0x~}~)" address topics (coerce data 'list)))

(defun dt-run (sc)
  "Run scenario SC on a fresh world; the list of disagreements with the expected run."
  (let* ((env (dt-val sc "env")) (pre (dt-val sc "preFull"))
         (n (dt-num (dt-val env "number"))) (ts (dt-num (dt-val env "timestamp")))
         (coinbase (dt-hex (dt-val env "coinbase"))) (world (make-world)) (bad '()))
    (flet ((bad (fmt &rest args) (push (apply #'format nil fmt args) bad)))
      (populate-world world (loop for a in (dt-keys pre)
                                  collect (let ((j (dt-val pre a)))
                                            (cons (dt-hex a)
                                                  (list :balance (dt-hex (dt-val j "balance")) :nonce (dt-hex (dt-val j "nonce"))
                                                        :code (dt-bytes (dt-val j "code"))
                                                        :storage (let ((s (dt-val j "storage")))
                                                                   (loop for k in (dt-keys s) collect (cons (dt-hex k) (dt-hex (dt-val s k))))))))))
      (let ((*current-world* world) (*receipt-cumulative-gas* 0) (*block-blob-gas* 0))
        (setf *current-block-number* n *el-fork-ord* nil)
        (arc-block-setup n nil ts)
        (setf *prague-delegation* (>= (el-fork) +fork-ord-prague+))
        (let ((ctx (list :timestamp ts :number n :base-fee (dt-num (dt-val env "baseFee"))
                         :gas-limit (dt-num (dt-val env "gasLimit")) :prev-randao 0 :coinbase coinbase
                         :chain-id (dt-num (dt-val env "chainId")) :excess-blob-gas 0
                         :blob-base-fee (block-blob-base-fee 0 (el-fork)))))
          (loop for tj in (dt-val sc "txs") for want in (dt-val sc "results") for idx from 0
                do (multiple-value-bind (gas status)
                       (run-evm-tx world (eita.input::decode-json-text (jsown:to-json tj) #'eita.input::decode-tx-object)
                                   ctx coinbase n idx)
                     (unless (and (eql status (dt-val want "status")) (eql gas (dt-val want "gasUsed")))
                       (bad "tx~D status/gas ~D/~D, expected ~D/~D" idx status gas (dt-val want "status") (dt-val want "gasUsed")))
                     (unless (equal (mapcar (lambda (l) (apply #'dt-log-key l)) *last-tx-logs*)
                                    (mapcar (lambda (l) (dt-log-key (dt-hex (dt-val l "address")) (mapcar #'dt-hex (dt-val l "topics"))
                                                                    (dt-bytes (dt-val l "data"))))
                                            (dt-val want "logs")))
                       (bad "tx~D logs differ" idx))))))
      (let ((post (dt-val sc "post")))
        (dolist (ak (dt-keys post))
          (let ((a (dt-hex ak)) (pj (dt-val post ak)))
            (if (dt-val pj "deleted")
                (when (or (plusp (balance-of world a)) (plusp (nonce-of world a)) (plusp (length (code-of world a))))
                  (bad "~(~40,'0x~) should be gone" a))
                (progn
                  (unless (and (= (balance-of world a) (dt-hex (dt-val pj "balance")))
                               (= (nonce-of world a) (dt-hex (dt-val pj "nonce")))
                               (equalp (coerce (code-of world a) '(vector (unsigned-byte 8))) (dt-bytes (dt-val pj "code"))))
                    (bad "~(~40,'0x~) balance/nonce/code: ~D/~D, expected ~D/~D" a (balance-of world a) (nonce-of world a)
                         (dt-hex (dt-val pj "balance")) (dt-hex (dt-val pj "nonce"))))
                  (let ((st (dt-val pj "storage")))
                    (dolist (k (dt-keys st))
                      (unless (= (storage-of world a (dt-hex k)) (dt-hex (dt-val st k)))
                        (bad "~(~40,'0x~)[~A] = ~(~x~), expected ~A" a k (storage-of world a (dt-hex k)) (dt-val st k)))))
                  (dolist (k (dt-val pj "zeroSlots"))
                    (unless (zerop (storage-of world a (dt-hex k)))
                      (bad "~(~40,'0x~)[~A] nonzero, expected 0" a k))))))))
      (nreverse bad))))

(let ((spec eita.chain::*chain-spec*) (net *arc-net*) (id +arc-chain-id+))
  (unwind-protect
       (progn
         (install-chain-spec! (arc-chain-spec "mainnet"))
         (setf *arc-net* "mainnet" +arc-chain-id+ 5042)
         (dolist (sc (jsown:parse (alexandria:read-file-into-string
                                   (merge-pathnames "data/arc-difftest.json" *load-truename*))))
           (let ((bad (handler-case (dt-run sc)
                        (error (e) (list (format nil "error: ~A" (remove #\Newline (princ-to-string e))))))))
             (if bad
                 (progn (incf *dt-fails*)
                        (format t "  FAIL  [~A] ~A~%~{        ~A~%~}" (dt-val sc "fork") (dt-val sc "name") bad))
                 (format t "  ok    [~A] ~A~%" (dt-val sc "fork") (dt-val sc "name"))))))
    (setf *arc-net* net +arc-chain-id+ id)
    (install-chain-spec! (or spec (eita.chain::make-chain-spec)))
    (setf eita.chain::*chain-spec* spec)))

(when (plusp *dt-fails*) (eita.test:finish :code 1))

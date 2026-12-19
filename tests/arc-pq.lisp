;;;; test-arc-pq.lisp — the Arc PQ precompile (0x1800…0004) against the chain, its Zero9
;;;; length order, and the Ed25519 precompile (0x1800…0006, Zero9) on arc-node v0.9.0's vectors.
;;;;
;;;; The fixture is a REAL call on Arc mainnet:
;;;; block 21 452 605 tx 17, a STATICCALL at depth 4 into 0x1800…0004 with 8 132
;;;; bytes of input. Alchemy's callTracer reports gasUsed = 230 006 and output
;;;; 0x…01 for it, and those two numbers are what this file asserts.
;;;;
;;;; Why a fixture test and not only the replay: a lazy-mode replay of that block
;;;; is RPC-bound (minutes), while this runs in a second and still pins both
;;;; halves of the contract — the gas, which the header gate would catch, and the
;;;; verdict, which it would NOT: the cost is identical either way, so a wrong
;;;; bool is invisible to every gas check in the system.
;;;;
;;;; Run: (eita.test:run-all :only '("arc-pq")), or (asdf:test-system "eita") for all suites.

(in-package #:eita.chain.arc)

(defparameter *fails* 0)

(defun chk (name got want)
  (if (equalp got want)
      (format t "  ok    ~A~%" name)
      (progn (incf *fails*)
             (format t "  FAIL  ~A~%        got  ~S~%        want ~S~%" name got want))))

(defun hex->u8 (s)
  (let ((v (make-array (floor (length s) 2) :element-type '(unsigned-byte 8))))
    (dotimes (i (length v) v)
      (setf (aref v i) (parse-integer s :start (* 2 i) :end (+ 2 (* 2 i)) :radix 16)))))

(defparameter *input*
  (hex->u8 (string-trim '(#\Newline #\Space)
                        (with-open-file (in (merge-pathnames "data/arc-pq-21452605-tx17.hex" *load-truename*))
                          (read-line in)))))

(defmacro with-input ((ptr len &optional (bytes '*input*)) &body body)
  "Copy BYTES into a foreign buffer, as a frame's input buffer would be."
  `(let ((,len (length ,bytes)))
     (cffi:with-foreign-object (,ptr :uint8 (max ,len 1))
       (dotimes (i ,len) (setf (cffi:mem-aref ,ptr :uint8 i) (aref ,bytes i)))
       ,@body)))

(format t "~&== Arc PQ precompile: block 21452605 tx 17 (the real call) ==~%")
(format t "  input ~D bytes, selector ~(~8,'0x~)~%" (length *input*)
        (with-input (p n) (arc-selector p n)))

;;; 1. The ABI decode finds the three arguments where the chain's call put them.
(with-input (p n)
  (multiple-value-bind (vk-off vk-len msg-off msg-len sig-off sig-len) (arc-bytes3-decode p n)
    (chk "selector" (arc-selector p n) +arc-pq-selector+)
    (chk "vk length"  vk-len  32)
    (chk "msg length" msg-len 32)
    (chk "sig length" sig-len 7856)
    (chk "vk offset"  vk-off  132)         ; 4 + 96 head + 32 length word
    (chk "offsets are inside the buffer"
         (and (< (+ vk-off vk-len) n) (< (+ msg-off msg-len) n) (<= (+ sig-off sig-len) n)) t)))

;;; 2. The whole precompile: gas AND verdict, against the trace.
(with-input (p n)
  (multiple-value-bind (used out ok) (arc-pq-verify p n 358134)   ; gas the chain forwarded
    (chk "gasUsed == the chain's 230006" used 230006)
    (chk "success" ok t)
    (chk "output == abi(true)" out (arc-abi-bool t))))

;;; 3. The gas is the emitted formula, and does not move with the verdict.
(chk "spec-arc-pq-verify-gas(1)" (spec-arc-pq-verify-gas 1) 230006)
(chk "spec-arc-pq-verify-gas(0)" (spec-arc-pq-verify-gas 0) 230000)
(chk "base/word/lengths from the spec"
     (list (spec-arc-pq-base-gas) (spec-arc-pq-msg-word-gas)
           (spec-arc-pq-vk-len) (spec-arc-pq-sig-len))
     (list 230000 6 32 7856))

;;; 4. A tampered message must verify FALSE — at exactly the same gas. This is
;;; the assertion that a lookalike SPHINCS+ (round 3.1 vs FIPS 205) fails.
(let ((bad (copy-seq *input*)))
  (setf (aref bad 132 ) (aref bad 132))                    ; (vk untouched)
  (setf (aref bad 196) (logxor 1 (aref bad 196)))          ; flip a message bit
  (with-input (p n bad)
    (multiple-value-bind (used out ok) (arc-pq-verify p n 358134)
      (chk "tampered message: still 230006 gas" used 230006)
      (chk "tampered message: success (the CALL succeeds)" ok t)
      (chk "tampered message: output == abi(false)" out (arc-abi-bool nil)))))

;;; 5. Early paths charge the 200 penalty and nothing else.
(with-input (p n (subseq *input* 0 3))
  (multiple-value-bind (used out ok) (arc-pq-verify p n 358134)
    (declare (ignore out))
    (chk "3-byte input: 200 gas, revert" (list used ok) (list 200 nil))))
(let ((short (subseq *input* 0 99)))                       ; selector + 95 head bytes
  (with-input (p n short)
    (multiple-value-bind (used out ok) (arc-pq-verify p n 358134)
      (declare (ignore out))
      (chk "truncated head: 200 gas, revert" (list used ok) (list 200 nil)))))

;;; 6. Two different ways a 31-byte verifying key is rejected, and they cost
;;; DIFFERENT gas — which is exactly why the strict decode has to match alloy.
;;;   (a) declare 31 but leave the 32nd byte set: non-zero padding, so
;;;       `abi_decode_raw_validate` fails and only the 200-gas penalty is charged;
;;;   (b) declare 31 AND zero that byte: the decode succeeds, the base and
;;;       per-word gas are charged, and only then comes the typed length revert.
(let ((bad (copy-seq *input*)))
  (setf (aref bad 131) 31)                                 ; vk length word -> 31
  (with-input (p n bad)
    (multiple-value-bind (used out ok) (arc-pq-verify p n 358134)
      (chk "vk length 31, dirty padding: decode fails for 200" (list used ok) (list 200 nil))
      (chk "vk length 31, dirty padding: revert message"
           out (arc-revert-bytes "Execution reverted")))))
(let ((bad (copy-seq *input*)))
  (setf (aref bad 131) 31)                                 ; vk length word -> 31
  (setf (aref bad (+ 132 31)) 0)                           ; …and its padding byte
  (with-input (p n bad)
    (multiple-value-bind (used out ok) (arc-pq-verify p n 358134)
      (chk "vk length 31, clean padding: charged 230006 then reverted"
           (list used ok) (list 230006 nil))
      (chk "vk length 31, clean padding: revert message"
           out (arc-revert-bytes "Invalid verifying key length")))))
;;; A short signature reverts the same way (a separate, typed message).
(let ((bad (copy-seq *input*)))
  (setf (aref bad 259) (logand #xff 7855))                 ; sig length word low byte
  (setf (aref bad 258) (ash 7855 -8))
  (setf (aref bad (+ 260 7855)) 0)                         ; and its padding byte
  (with-input (p n bad)
    (multiple-value-bind (used out ok) (arc-pq-verify p n 358134)
      (chk "sig length 7855: charged 230006 then reverted" (list used ok) (list 230006 nil))
      (chk "sig length 7855: revert message"
           out (arc-revert-bytes "Invalid signature length")))))

;;; 7. Out of gas one unit below base + words; fine at exactly base + words.
(with-input (p n)
  (multiple-value-bind (used out ok) (arc-pq-verify p n 230005)
    (declare (ignore out))
    (chk "230005 gas: OOG consumes the pool" (list used ok) (list 230005 nil)))
  (multiple-value-bind (used out ok) (arc-pq-verify p n 230006)
    (declare (ignore out))
    (chk "230006 gas: exactly enough" (list used ok) (list 230006 t))))

;;; 8. The parameter-set guard the library carries.
(chk "libeita_pq self-test" (progn (arc-pq-ensure-lib!) (%arc-slhdsa-selftest)) 1)

;;; 9. Zero9: a wrong length is an early revert, 200 gas before the base (Pq.lengthError).
(let ((*arc-zero9* t))
  (flet ((run (bytes gas) (with-input (p n bytes) (multiple-value-list (arc-pq-verify p n gas))))
         (vk31 () (let ((b (copy-seq *input*))) (setf (aref b 131) 31 (aref b (+ 132 31)) 0) b)))
    (chk "Zero9: the real call is unchanged" (butlast (run *input* 358134) 0)
         (list 230006 (arc-abi-bool t) t))
    (chk "Zero9: vk length 31 reverts early" (run (vk31) 358134)
         (list 200 (arc-revert-bytes "Invalid verifying key length") nil))
    (let ((b (copy-seq *input*)))
      (setf (aref b 259) (logand #xff 7855) (aref b 258) (ash 7855 -8) (aref b (+ 260 7855)) 0)
      (chk "Zero9: sig length 7855 reverts early" (run b 358134)
           (list 200 (arc-revert-bytes "Invalid signature length") nil)))
    (chk "Zero9: 1000 gas, wrong length: a revert, not a halt" (first (run (vk31) 1000)) 200)
    (chk "Zero9: 199 gas, wrong length: OOG" (butlast (run (vk31) 199)) (list 199 #()))
    (let ((*arc-zero9* nil))
      (chk "pre-Zero9: 1000 gas, wrong length: OOG" (butlast (run (vk31) 1000)) (list 1000 #())))))

;;; 10. Ed25519 (0x1800…0006): arc-node v0.9.0 crates/precompiles/src/ed25519.rs's tests and
;;; crates/shared/src/consensus_key.rs's key vectors, gas and verdict through rust/pq.
(defun abi3 (sel vk msg sig)
  "SEL ‖ abi.encode(bytes vk, bytes msg, bytes sig)."
  (let* ((parts (list vk msg sig)) (out (make-array 4 :element-type '(unsigned-byte 8)
                                                       :adjustable t :fill-pointer 4))
         (off 96))
    (flet ((word (v) (loop for k from 31 downto 0 do (vector-push-extend (ldb (byte 8 (* 8 k)) v) out))))
      (dotimes (i 4) (setf (aref out i) (ldb (byte 8 (* 8 (- 3 i))) sel)))
      (dolist (x parts) (word off) (incf off (+ 32 (* 32 (ceiling (length x) 32)))))
      (dolist (x parts)
        (word (length x))
        (loop for b across x do (vector-push-extend b out))
        (loop repeat (- (* 32 (ceiling (length x) 32)) (length x)) do (vector-push-extend 0 out)))
      (coerce out '(simple-array (unsigned-byte 8) (*))))))

(defun ed-run (vk msg sig &key (gas 1000000) (sel +arc-ed25519-selector+))
  (let ((in (abi3 sel vk msg sig)))
    (with-input (p n in) (multiple-value-list (arc-precompile-run +arc-ed25519+ 3 0 p n gas t 0)))))

(defun ascii (s) (map '(vector (unsigned-byte 8)) #'char-code s))
(defparameter *vk* (hex->u8 "3d4017c3e843895a92b70aa74d1b7ebc9c982ccf2ec4968cc0cd55f12af4660c")) ; RFC 8032 TEST 2
(defparameter *msg* (hex->u8 "72"))
(defparameter *sig* (hex->u8 "92a009a9f0d4cab8720e820b5f642540a2b27b5416503f8fb3762223ebdb69da085ac1e43e15996e458f3613d0f11d8c387b2eaeb4302aeeb00d291612bb0c00"))
(defparameter *torsion-vk* (hex->u8 "ea4a6c63e29c520abef5507b132ec5f9954776aebebe7b92421eea691446d22c"))
(defun ok (gas v) (list gas (arc-abi-bool v) t))
(defun rev (gas msg) (list gas (arc-revert-bytes msg) nil))

(chk "Ed25519 only from Zero9" (list (arc-precompile-p +arc-ed25519+)
                                     (let ((*arc-zero9* t)) (arc-precompile-p +arc-ed25519+)))
     (list nil t))
(chk "spec gas/lengths" (list (spec-arc-ed25519-verify-gas 0) (spec-arc-ed25519-verify-gas 1)
                              (spec-arc-ed25519-vk-len) (spec-arc-ed25519-sig-len))
     (list 25000 25022 32 64))
(chk "rfc8032 test 2: valid, 25022" (ed-run *vk* *msg* *sig*) (ok 25022 t))
(chk "flipped message: false, same gas" (ed-run *vk* (hex->u8 "73") *sig*) (ok 25022 nil))
(chk "non-canonical S (S + L): false" (ed-run *vk* *msg* (hex->u8 "92a009a9f0d4cab8720e820b5f642540a2b27b5416503f8fb3762223ebdb69daf52db7415978abc61b2c2eb6aeebfca0387b2eaeb4302aeeb00d291612bb0c10")) (ok 25022 nil))
(chk "ZIP-215 torsion R: true" (ed-run *torsion-vk* (ascii "ZIP-215 torsion R") (hex->u8 "c76d83aa303646968bf86e2fa585dac8dd6fa801d5df7048966ab8bf847cef88a4940c8eb02d4feabf302d6ed2e24f8b6e3a227ef84e77913307eab7add30007")) (ok 25022 t))
(chk "ZIP-215 non-canonical R: true" (ed-run *torsion-vk* (ascii "ZIP-215 non-canonical R") (hex->u8 "eeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7f6bdd1117fd0eddb70580035d5982e3869a84ebd70e31078d2b211c738f46df09")) (ok 25022 t))
(chk "identity key (ZIP-215 vector 2): small-order revert" (ed-run (hex->u8 "0100000000000000000000000000000000000000000000000000000000000000") (ascii "Zcash") (hex->u8 "c7176a703d4dd84fba3c0b760d10670f2a2053fa2c39ccc64ec7fd7792ac037a0000000000000000000000000000000000000000000000000000000000000000")) (rev 25022 "Small-order verifying key"))
(loop for (name hex msg) in '(("speccheck case 10" "ecffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff" "Non-canonical verifying key")
                              ("y = p + 1" "eeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7f" "Non-canonical verifying key")
                              ("speccheck case 0" "c7176a703d4dd84fba3c0b760d10670f2a2053fa2c39ccc64ec7fd7792ac03fa" "Small-order verifying key")
                              ("speccheck case 2" "f7badec5b8abeaf699583992219b7b223f1df3fbbea919844e3f7c554a43dd43" "Mixed-order verifying key")
                              ("not on curve" "0101010101010101010101010101010101010101010101010101010101010100" "Invalid verifying key"))
      do (chk (format nil "key ~A: ~A after the charge" name msg) (ed-run (hex->u8 hex) *msg* *sig*) (rev 25022 msg)))
(chk "rfc8032 test 1 key is admitted (false, not a revert)" (ed-run (hex->u8 "d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a") *msg* *sig*) (ok 25022 nil))
(loop for (len gas) in '((0 25000) (1 25022) (32 25022) (33 25044) (64 25044) (65 25066))
      do (chk (format nil "~D-byte message: ~D gas" len gas)
              (ed-run *vk* (make-array len :element-type '(unsigned-byte 8) :initial-element #xa5) *sig*)
              (ok gas nil)))
(let ((big (make-array 65536 :element-type '(unsigned-byte 8) :initial-element #xa5)))
  (chk "vk 31 bytes, 64 KiB message: 200" (ed-run (subseq *vk* 0 31) big *sig*) (rev 200 "Invalid verifying key length"))
  (chk "vk 33 bytes: 200" (ed-run (make-array 33 :element-type '(unsigned-byte 8) :initial-element 0) big *sig*) (rev 200 "Invalid verifying key length"))
  (chk "sig 63 bytes: 200" (ed-run *vk* big (subseq *sig* 0 63)) (rev 200 "Invalid signature length"))
  (chk "sig 65 bytes: 200" (ed-run *vk* big (concatenate '(vector (unsigned-byte 8)) *sig* #(0))) (rev 200 "Invalid signature length"))
  (chk "vk length before sig length" (ed-run (subseq *vk* 0 31) big (subseq *sig* 0 63)) (rev 200 "Invalid verifying key length"))
  (chk "sig length before the key policy" (ed-run (hex->u8 "0100000000000000000000000000000000000000000000000000000000000000") big (subseq *sig* 0 63)) (rev 200 "Invalid signature length"))
  (chk "wrong length at 199 gas: OOG" (butlast (ed-run (subseq *vk* 0 31) big *sig* :gas 199)) (list 199 #())))
(chk "25021 gas: OOG" (butlast (ed-run *vk* *msg* *sig* :gas 25021)) (list 25021 #()))
(chk "25022 gas: exactly enough" (ed-run *vk* *msg* *sig* :gas 25022) (ok 25022 t))
(chk "unknown selector: 200" (ed-run *vk* *msg* *sig* :sel 0) (rev 200 "Invalid selector"))
(with-input (p n (hex->u8 "0102"))
  (chk "2-byte input: 200" (multiple-value-list (arc-precompile-run +arc-ed25519+ 3 0 p n 1000 t 0))
       (rev 200 "Input too short")))
(with-input (p n (hex->u8 "17046c15"))
  (chk "selector, no arguments: 200" (multiple-value-list (arc-precompile-run +arc-ed25519+ 3 0 p n 1000 t 0))
       (rev 200 "Execution reverted")))

(format t "~&~A~%" (if (zerop *fails*) "ALL PQ AND ED25519 CHECKS PASS" (format nil "~D FAILURE(S)" *fails*)))
(finish-output)
(eita.test:finish :code (if (zerop *fails*) 0 1))

;;;; tests/tx-hash.lisp — a tx's hash is keccak of its envelope, checked against mainnet.
;;;;
;;;; Mainnet legacy txs as eth_getTransactionByHash returns them (Etherscan, 2026-12-02): before
;;;; Homestead, The DAO era, and after Spurious Dragon both unprotected (v 27/28) and EIP-155
;;;; (v 37/38). Through the block decoder, each must: carry the hash keccak(tx-envelope) gives,
;;;; pass the verifier's hash check, recover its sender; and with the hash dropped (a source
;;;; without hashes, which once put 0 in a fact log's 4.9 M early blocks) fail that check, and
;;;; get it back from `fill-tx-hashes!`.

(in-package #:eita.chain)

(defparameter *tx-hash-mainnet*
  '(
    ("pre-Homestead: the first tx, block 46,147"
     "{\"from\":\"0xa1e4380a3b1f749673e270229993ee55f35663b4\",\"gas\":\"0x5208\",\"gasPrice\":\"0x2d79883d2000\",\"hash\":\"0x5c504ed432cb51138bcf09aa5e8a410dd4a1e204ef84bfed1be16dfba1b22060\",\"input\":\"0x\",\"nonce\":\"0x0\",\"to\":\"0x5df9b87991262f6ba471f09758cde1c0fc1de734\",\"value\":\"0x7a69\",\"type\":\"0x0\",\"v\":\"0x1c\",\"r\":\"0x88ff6cf0fefd94db46111149ae4bfc179e9b94721fffd821d38d16464b3f71d0\",\"s\":\"0x45e0aff800961cfce805daef7016b9b675c137a6a41a548f7b60a3484c06a33a\"}")
    ("2016: The DAO attack, block 1,718,497"
     "{\"from\":\"0x969837498944ae1dc0dcac2d0c65634c88729b2d\",\"gas\":\"0x47e7c4\",\"gasPrice\":\"0x5d21dba00\",\"hash\":\"0x0ec3f2488a93839524add10ea229e773f6bc891b4eb4794c3337d4495263790b\",\"input\":\"0xc4463c80000000000000000000000000000000000000000000000000000000000000003b000000000000000000000000b656b2a9c3b2416437a811e07466ca712f5a5b5a000000000000000000000000f835a0247b0063c04ef22006ebe57c5f11977cc40000000000000000000000000000000000000000000000000000000000000009000000000000000000000000f35e2cc8e6523d683ed44870f5b7cc785051a77d\",\"nonce\":\"0xb\",\"to\":\"0xc0ee9db1a9e07ca63e4ff0d5fb6f86bf68d47b89\",\"value\":\"0x775ec7b96add6c8f0\",\"type\":\"0x0\",\"v\":\"0x1b\",\"r\":\"0x63e1d39bdc0fa652e6d1ab267c9b4d24ead4182296ec51d89950ec1db6aeb842\",\"s\":\"0x1db2e243342fc08605e1d353af7f9fd4607e9bc4cef1b37a37d240f001bb7ed2\"}")
    ("block 4,800,000 tx 89: unprotected (v 28) after Spurious Dragon"
     "{\"from\":\"0x300d27e008723c31915f96f92efd977dc373784a\",\"gas\":\"0x3d090\",\"gasPrice\":\"0xee6b2800\",\"hash\":\"0x4b76bb588254ee2f5ec93c6d8d9ff243a03def5ece5d2aa98c545cc17aa325ab\",\"input\":\"0x2e1a7d4d0000000000000000000000000000000000000000000000002241f00acfa86000\",\"nonce\":\"0x2\",\"to\":\"0x8d12a197cb00d4747a1fe03395095ce2a5cc6819\",\"value\":\"0x0\",\"type\":\"0x0\",\"v\":\"0x1c\",\"r\":\"0x98934f84aee33d8c9d44056847607f0b36144e13849bf3164df76d50c6cc0fdb\",\"s\":\"0x58dccff8428f6bfbfb924fbe91aff0d5ceb0a90cd0f3fd9b27f9e54fce4cc885\"}")
    ("block 4,800,000 tx 15: EIP-155 (v 37)"
     "{\"from\":\"0x3f5ce5fbfe3e9af3971dd833d26ba9b5c936f0be\",\"gas\":\"0x5208\",\"gasPrice\":\"0xf224d4a00\",\"hash\":\"0xe0d2754e648ad55cb4969f78b8f399368b2c2c9063d70f30577b2942123532eb\",\"input\":\"0x\",\"nonce\":\"0xd8f12\",\"to\":\"0x5de6f2700909c70f19255a4b6f1859ae16cc44b6\",\"value\":\"0x3bce290f80a9c00\",\"type\":\"0x0\",\"chainId\":\"0x1\",\"v\":\"0x25\",\"r\":\"0x6ae4d5c890371ca00bdf6969466dfcff7d1f231112e84ef60630dde8b0dd4d49\",\"s\":\"0x5d4a7001e89ec71f58cb29eb671c2afcb857c2412a2f40c2781720eb3be39a56\"}")))

(let ((fails 0))
  (loop for (name json) in *tx-hash-mainnet*
        do (let* ((tx (eita.input::decode-json-text json #'eita.input::decode-tx-object))
                  (want (tx-hash tx)))
             (flet ((check (what ok) (unless ok (incf fails) (format t "~&  FAIL ~A: ~A~%" name what))))
               (check "the hash is keccak(envelope)" (= want (envelope-hash (tx-envelope tx))))
               (check "the verifier accepts it" (null (first-unverified-hash (list tx))))
               (check "the sender recovers" (eql (tx-sender tx) (recover-tx-sender tx)))
               (setf (tx-hash tx) 0)
               (check "a missing hash is refused" (eql 0 (first-unverified-hash (list tx))))
               (fill-tx-hashes! (list tx))
               (check "a hash-less source gets it" (= want (tx-hash tx))))))
  (format t "~&  ~D txs, ~D failures~%" (length *tx-hash-mainnet*) fails)
  (unless (zerop fails) (eita.test:finish :code 1)))

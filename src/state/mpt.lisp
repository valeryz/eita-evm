;;;; mpt.lisp — Common Lisp Merkle-Patricia Trie (Ethereum state root).
;;;;
;;;; Pure-CL mirror of lean/Evm/Trie.lean (patricialise / hexPrefix /
;;;; nodeRef / root). RLP follows lean/Evm/Rlp.lean.
;;;;
;;;; REPRESENTATION DIVERGENCE FROM THE LEAN REFERENCE (deliberate).
;;;; Lean carries a nibble path as `List UInt8`; here it is a
;;;; (SIMPLE-ARRAY (UNSIGNED-BYTE 8) (*)), one nibble per element, and
;;;; recursion carries a START OFFSET instead of taking list tails. A CL
;;;; list cell is 24 bytes with the nibble packed into the pointer slot, so
;;;; a 32-byte key cost 1 536 bytes as a list against 64 as a vector — 24x.
;;;; That mattered because `trie-root` materialises one path per key BEFORE
;;;; patricialise and holds them all for the whole build: rebuilding the
;;;; storage trie of Arc's largest contract (14 618 285 slots) needed 22.5 GB
;;;; of nibble lists at once and exhausted a 20 GB heap.
;;;; Roots are unchanged: the Lean reference keeps its list representation on
;;;; purpose, so the Lean replays stay an INDEPENDENT cross-check of this file
;;;; (state/root.lisp computes roots without building it). Paths are treated as
;;;; IMMUTABLE — subpaths may share structure with their parent vector.
;;;;
;;;; Entry point:
;;;;   (account-state-root accounts)
;;;; where ACCOUNTS is a list of (addr nonce balance storage-alist code-bytes),
;;;; storage-alist = ((slot . value) ...). Returns the 32-byte root vector.
;;;;
;;;; This file only DEFINES things; it loads CFFI + libeita for keccak so it
;;;; can stand alone (it does not depend on replay-cl).


(in-package #:eita.mpt)

;;; --------------------------------------------------------------------
;;; Keccak FFI (the same entry points as eita.core; kept pluggable).
;;; --------------------------------------------------------------------

;; libeita is opened by native/libraries.lisp (the one place).
(defcfun ("eita_keccak256" eita-keccak256) :void
  (input :pointer) (inlen :uint64) (output :pointer))

;; ARMv8.2 FEAT_SHA3-accelerated keccak (lean/c/keccak_sha3.c) — bit-identical to
;; the portable one (verified), used by the trie since it is hashing-bound.
(defcfun ("eita_keccak256_sha3" eita-keccak256-sha3) :void
  (input :pointer) (inlen :uint64) (output :pointer))

(defun %keccak-via (cfn bytes)
  "Hash BYTES (a sequence of u8) via CFN, return a fresh 32-byte vector."
  (let ((in (coerce bytes '(simple-array (unsigned-byte 8) (*))))
        (out (make-array 32 :element-type '(unsigned-byte 8))))
    (with-pointer-to-vector-data (i in)
      (with-pointer-to-vector-data (o out) (funcall cfn i (length in) o)))
    out))

(defun keccak256-bytes (bytes)      (%keccak-via #'eita-keccak256 bytes))
(defun keccak256-sha3-bytes (bytes) (%keccak-via #'eita-keccak256-sha3 bytes))

;; Indirection so the keccak backend is swappable; default to SHA3-accelerated.
(defparameter *keccak* #'keccak256-sha3-bytes
  "Function: (sequence-of-u8) -> 32-byte vector.")

(declaim (inline %keccak))
(defun %keccak (bytes) (funcall *keccak* bytes))

;;; --------------------------------------------------------------------
;;; Byte helpers
;;; --------------------------------------------------------------------

(defun b (&rest elts) (coerce elts '(vector (unsigned-byte 8))))

(defun int->be-bytes (n)
  "Minimal big-endian byte vector for non-negative N. Zero -> empty
   vector (mirrors Rlp.natToBytes)."
  (if (zerop n)
      (make-array 0 :element-type '(unsigned-byte 8))
      (let ((acc '()))
        (loop for v = n then (ash v -8)
              while (plusp v)
              do (push (logand v 255) acc))
        (coerce acc '(vector (unsigned-byte 8))))))

(defun int->be-bytes-fixed (n width)
  "Fixed-WIDTH big-endian byte vector for N (zero-padded on the left)."
  (let ((out (make-array width :element-type '(unsigned-byte 8))))
    (loop for i from (1- width) downto 0
          do (setf (aref out i) (logand n 255)) (setf n (ash n -8)))
    out))

(defun bytes->hex (bytes)
  (string-downcase
   (with-output-to-string (s)
     (map nil (lambda (x) (format s "~2,'0X" x)) bytes))))

;;; --------------------------------------------------------------------
;;; RLP encoding — mirrors lean/Evm/Rlp.lean (Item = bytes | list).
;;; Items here are represented as:
;;;   (:bytes . <vector>)   or   (:list <item> <item> ...)
;;; encode returns a u8 vector.
;;; --------------------------------------------------------------------

(defun rlp-bytes (v) (cons :bytes (coerce v '(vector (unsigned-byte 8)))))
(defun rlp-list (&rest items) (cons :list items))
(defun rlp-list* (items) (cons :list items))

(defun rlp-write-length (len offset out pos)
  "Write the length prefix of a LEN-byte payload (OFFSET #x80 strings, #xc0 lists) into
   OUT at POS (OUT NIL: only measure); return its size. Mirrors Rlp.encodeLength."
  (if (< len 56)
      (progn (when out (setf (aref out pos) (+ offset len))) 1)
      (let ((n (ceiling (integer-length len) 8)))
        (when out
          (setf (aref out pos) (+ offset 55 n))
          (loop for i from 1 to n do (setf (aref out (+ pos i)) (ldb (byte 8 (* 8 (- n i))) len))))
        (1+ n))))

(defun rlp-write (item out pos)
  "Write ITEM's encoding into OUT from POS (OUT NIL: only measure); return where it ends. Nothing
   is allocated (a fresh prefix per item per pass would be a fifth of the replay's
   allocation, in the receipts root)."
  (declare (type (or null (simple-array (unsigned-byte 8) (*))) out) (type fixnum pos))
  (let* ((bytes (eq (car item) :bytes))
         (len (if bytes (length (cdr item)) (loop for x in (cdr item) sum (rlp-write x nil 0)))))
    (unless (and bytes (= len 1) (< (aref (cdr item) 0) #x80))
      (incf pos (rlp-write-length len (if bytes #x80 #xc0) out pos)))
    (cond (bytes (when out (replace out (cdr item) :start1 pos)) (+ pos len))
          (out (dolist (x (cdr item) pos) (setf pos (rlp-write x out pos))))
          (t (+ pos len)))))

(defun rlp-encode (item)
  "Encode an RLP ITEM to a u8 vector, written into one buffer (not copied once per level
   of nesting, which would cost a fifth of the replay, in the receipts root). Mirrors Rlp.encode."
  (let ((out (make-array (rlp-write item nil 0) :element-type '(unsigned-byte 8))))
    (rlp-write item out 0)
    out))

;;; --------------------------------------------------------------------
;;; Nibbles + hexPrefix — mirrors Trie.lean.
;;; --------------------------------------------------------------------

(deftype nibbles () '(simple-array (unsigned-byte 8) (*)))

(declaim (inline make-nibbles))
(defun make-nibbles (n) (make-array n :element-type '(unsigned-byte 8)))

(defun bytes->nibbles (bytes)
  "High nibble then low nibble for each byte (Trie.bytesToNibbles), as a
   nibble VECTOR. One allocation of 2N bytes, not 2N list cells."
  (let* ((v (if (typep bytes 'nibbles)
                bytes
                (coerce bytes '(simple-array (unsigned-byte 8) (*)))))
         (len (length v))
         (out (make-nibbles (* 2 len))))
    (declare (type nibbles v out))
    (dotimes (i len out)
      (let ((byte (aref v i)))
        (setf (aref out (* 2 i))      (ash byte -4)
              (aref out (1+ (* 2 i))) (logand byte #x0f))))))

(defun hex-prefix (path is-leaf &optional (start 0) (end (length path)))
  "Compact (hex-prefix) encoding of the nibble range PATH[START..END)
   (Trie.hexPrefix): the flag byte (with the first nibble when the range is odd), then
   the remaining nibbles packed in pairs. Filled in place: one allocation per node path."
  (declare (type nibbles path) (type fixnum start end))
  (let* ((n (- end start))
         (out (make-array (1+ (floor n 2)) :element-type '(unsigned-byte 8)))
         (flag (if is-leaf #x20 #x00)))
    (declare (type fixnum n))
    (if (oddp n)
        (progn (setf (aref out 0) (logior flag #x10 (aref path start))) (incf start))
        (setf (aref out 0) flag))
    (loop for i of-type fixnum from 1 below (length out)
          for p of-type fixnum from start by 2
          do (setf (aref out i) (logior (ash (aref path p) 4) (aref path (1+ p)))))
    out))

;;; --------------------------------------------------------------------
;;; patricialise — mirrors Trie.lean. Items are (nibble-vector . value),
;;; with a DEPTH of already-consumed nibbles threaded through the recursion.
;;; Returns an RLP Item (not a Node), exactly like the Lean reference.
;;; --------------------------------------------------------------------

(defun common-prefix-len (items depth)
  "Longest common prefix length of every item key beyond DEPTH.
   No allocation (no fresh prefix lists)."
  (let* ((k0 (car (first items)))
         (lim (- (length k0) depth)))
    (declare (type nibbles k0))
    (dotimes (i lim lim)
      (let ((nib (aref k0 (+ depth i))))
        (dolist (kv (rest items))
          (let ((k (car kv)))
            (declare (type nibbles k))
            (when (or (<= (length k) (+ depth i))
                      (/= (aref k (+ depth i)) nib))
              (return-from common-prefix-len i))))))))

(defun partition-16 (items depth)
  "Bucket ITEMS by the nibble at DEPTH. Returns (values buckets terminal);
   TERMINAL is the value of the key that ENDS at DEPTH, or NIL.
   The item conses are reused as-is — the dropped nibble is expressed by the
   caller recursing at DEPTH+1, so no key is copied or rebuilt per level."
  (let ((buckets (make-array 16 :initial-element '()))
        (terminal nil))
    (dolist (kv items)
      (let ((k (car kv)))
        (declare (type nibbles k))
        (if (= (length k) depth)
            (setf terminal (cdr kv))
            (push kv (aref buckets (aref k depth))))))
    ;; Preserve input order within a bucket (push reverses).
    (dotimes (i 16) (setf (aref buckets i) (nreverse (aref buckets i))))
    (values buckets terminal)))

(defun node-ref (rlp-item)
  "Wrap a node's RLP Item as it appears in its parent: inline if its
   encoding is < 32 bytes, else .bytes keccak256(encoding). Mirrors
   Trie.nodeRef."
  (let ((enc (rlp-encode rlp-item)))
    (if (< (length enc) 32)
        rlp-item
        (rlp-bytes (%keccak enc)))))

(defun patricialise (items &optional (depth 0))
  "Build the root RLP Item for (nibble-key . value) ITEMS (Trie.patricialise),
   where every key has already had its first DEPTH nibbles consumed. Every
   item at one call shares that DEPTH, which is why threading an integer
   replaces the reference's per-level `map` over freshly stripped keys.
   Empty value encoded as the empty byte string."
  (cond
    ((null items) (rlp-bytes (make-array 0 :element-type '(unsigned-byte 8))))
    ((null (cdr items))
     (let* ((kv (car items)) (k (car kv)) (v (cdr kv)))
       (rlp-list (rlp-bytes (hex-prefix k t depth)) (rlp-bytes v))))
    (t
     (let ((clen (common-prefix-len items depth)))
       (if (plusp clen)
           (let ((sub (patricialise items (+ depth clen))))
             (rlp-list (rlp-bytes (hex-prefix (car (first items)) nil
                                              depth (+ depth clen)))
                       (node-ref sub)))
           (multiple-value-bind (buckets terminal) (partition-16 items depth)
             (let ((children
                     (loop for i below 16
                           collect (let ((bucket (aref buckets i)))
                                     (if (null bucket)
                                         (rlp-bytes (make-array 0 :element-type '(unsigned-byte 8)))
                                         (node-ref (patricialise bucket (1+ depth))))))))
               (rlp-list* (append children
                                  (list (rlp-bytes (or terminal
                                                       (make-array 0 :element-type '(unsigned-byte 8)))))))))))) ))

;;; --------------------------------------------------------------------
;;; Root — mirrors Trie.rootBytes.
;;; --------------------------------------------------------------------

(defparameter *empty-root-bytes*
  ;; keccak256(rlp("")) = keccak256(0x80).
  nil)

(defun empty-root-bytes ()
  (or *empty-root-bytes*
      (setf *empty-root-bytes* (%keccak (b #x80)))))

(defun trie-root (items)
  "Trie root (32-byte vector) for (key . value) byte-string ITEMS.
   Mirrors Trie.rootBytes: empty -> emptyRoot; else keccak(rlp(rootNode)),
   regardless of how short rlp(rootNode) is."
  (if (null items)
      (empty-root-bytes)
      ;; One nibble VECTOR per key (64 B + header) instead of one 64-cell list
      ;; (1 536 B), and patricialise then copies no key at all.
      (let* ((nibble-items (mapcar (lambda (kv)
                                     (cons (bytes->nibbles (car kv)) (cdr kv)))
                                   items))
             (root-node (patricialise nibble-items 0)))
        (%keccak (rlp-encode root-node)))))

;;; --------------------------------------------------------------------
;;; Ethereum state semantics.
;;; --------------------------------------------------------------------

(defparameter *empty-code-hash*
  ;; keccak256("") — populated lazily.
  nil)

(defun empty-code-hash ()
  (or *empty-code-hash*
      (setf *empty-code-hash*
            (%keccak (make-array 0 :element-type '(unsigned-byte 8))))))

(defun rlp-uint (n)
  "RLP Item for a non-negative integer as a minimal big-endian string."
  (rlp-bytes (int->be-bytes n)))

(defun storage-root (storage-alist)
  "Per-account storage trie root (32-byte vector).
   key = keccak256(32-byte BE slot); value = RLP(minimal-BE bytes of value).
   Empty storage -> emptyRoot. Slots with value 0 are omitted (they are
   not present in the trie)."
  (let ((items '()))
    (dolist (kv storage-alist)
      (let ((slot (car kv)) (val (cdr kv)))
        (unless (zerop val)
          (let ((key (%keccak (int->be-bytes-fixed slot 32)))
                ;; value is RLP(minimal-BE(val)), then that *encoded* string
                ;; is the trie value.
                (rlpval (rlp-encode (rlp-uint val))))
            (push (cons key rlpval) items)))))
    (trie-root (nreverse items))))

(defun account-leaf-value (nonce balance storage-root-bytes code-hash-bytes)
  "RLP([nonce, balance, storageRoot, codeHash]) as a u8 vector. NONCE and BALANCE are
   integers, or already their minimal big-endian bytes (a snapshot record's, unconverted)."
  (flet ((uint (x) (if (integerp x) (rlp-uint x) (rlp-bytes x))))
    (rlp-encode
     (rlp-list (uint nonce)
               (uint balance)
               (rlp-bytes storage-root-bytes)
               (rlp-bytes code-hash-bytes)))))

(defun account-state-root (accounts)
  "World state root (32-byte vector).
   ACCOUNTS: list of (addr nonce balance storage-alist code-bytes).
   storage-alist = ((slot . value) ...) ; code-bytes = u8 sequence or NIL.
   key = keccak256(20-byte BE addr) -> RLP([nonce,balance,storageRoot,codeHash])."
  (let ((items '()))
    (dolist (acct accounts)
      (destructuring-bind (addr nonce balance storage-alist code-bytes) acct
        (let* ((key (%keccak (int->be-bytes-fixed addr 20)))
               (sroot (storage-root storage-alist))
               (chash (if (and code-bytes (plusp (length code-bytes)))
                          (%keccak code-bytes)
                          (empty-code-hash)))
               (val (account-leaf-value nonce balance sroot chash)))
          (push (cons key val) items))))
    (trie-root (nreverse items))))

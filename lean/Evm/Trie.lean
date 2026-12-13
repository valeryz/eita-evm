/-
  Evm.Trie — Modified Merkle Patricia Trie.

  EELS reference: ethereum/<fork>/trie.py. The MPT is fork-invariant so
  this module lives at the top of the spec; per-fork code parameterises
  the (key, value) shape but reuses the algorithm here.

  Yellow Paper Appendix D defines the trie structurally:
    - Empty trie:        keccak256(rlp(b'')) = `emptyRoot` below.
    - Leaf node:         [hexPrefix(path, leaf=true), value]
    - Extension node:    [hexPrefix(path, leaf=false), nodeRef(child)]
    - Branch node:       [child_0, …, child_15, value_at_this_level]

  Node-ref rule: a child is embedded inline (as its RLP) when the RLP is
  < 32 bytes, otherwise as `keccak256(rlp(child))`. Within the parent's
  RLP list this is just "an Rlp.Item": the inline form is the child's
  own structured item; the long form is `.bytes hash`.
-/

import Evm.BaseTypes
import Evm.Rlp
import Evm.Crypto.Hash

namespace Evm.Trie

/-! ## Nibble manipulation -/

/-- A byte's two nibbles, high then low. -/
def nibblesOf (byte : UInt8) : List UInt8 := [byte >>> 4, byte &&& 0x0f]

/-- Decompose a byte string into nibbles (high then low for each byte). -/
def bytesToNibbles (b : Bytes) : List UInt8 := b.data.toList.flatMap nibblesOf

/-- Pack nibble pairs into bytes; a trailing odd nibble is dropped. -/
def packList : List UInt8 → List UInt8
  | hi :: lo :: tail => ((hi <<< 4) ||| lo) :: packList tail
  | _ => []

/-- Pack a sequence of nibbles (must be even length) into bytes,
    each byte taking two consecutive nibbles. -/
def packNibbles (ns : List UInt8) : Bytes := ⟨(packList ns).toArray⟩

/-- "Hex-prefix" / compact encoding of a nibble sequence for a node
    path. First nibble of the output encodes leaf-vs-extension and
    parity; subsequent bytes pack pairs of nibbles. -/
def hexPrefix (path : List UInt8) (isLeaf : Bool) : Bytes :=
  let flag : UInt8 := if isLeaf then 0x20 else 0x00
  let odd  := path.length % 2 = 1
  if odd then
    let first := flag ||| 0x10 ||| (path.headD 0)
    ByteArray.mk #[first] ++ packNibbles (path.tailD [])
  else
    ByteArray.mk #[flag] ++ packNibbles path

/-! ## Patricialise

Total (L0): the recursion is on `msz`, the keys' lengths plus one each. Both recursive calls
take `prefixed p items` for a non-empty `p` some key has, which strips at least one nibble
from every key it keeps. -/

/-- The longest common prefix of two keys. -/
def commonPrefix : List UInt8 → List UInt8 → List UInt8
  | a :: as', b :: bs' => if a = b then a :: commonPrefix as' bs' else []
  | _, _ => []

/-- The longest common prefix of a list of keys (`[]` for none). -/
def listCommonPrefix : List (List UInt8) → List UInt8
  | []                 => []
  | [xs]               => xs
  | xs :: ys :: rest   => listCommonPrefix (commonPrefix xs ys :: rest)
termination_by ks => ks.length

/-- The leaves under prefix `p`, in their order, with `p` stripped from their keys. -/
def prefixed (p : List UInt8) (items : List (List UInt8 × Bytes)) : List (List UInt8 × Bytes) :=
  items.filterMap fun kv => if p.isPrefixOf kv.1 then some (kv.1.drop p.length, kv.2) else none

/-- The value at a branch: the last leaf whose key ends there (`""` when none does). -/
def terminal (items : List (List UInt8 × Bytes)) : Bytes :=
  ((items.filter (·.1.isEmpty)).map (·.2)).getLastD Bytes.empty

/-- The termination measure: every key's length plus one. -/
def msz (items : List (List UInt8 × Bytes)) : Nat := (items.map fun kv => kv.1.length + 1).sum

theorem msz_prefixed_lt {p : List UInt8} (hp : p ≠ []) :
    ∀ {items : List (List UInt8 × Bytes)}, (∃ kv ∈ items, p.isPrefixOf kv.1) →
      msz (prefixed p items) < msz items := by
  have hle : ∀ (items : List (List UInt8 × Bytes)), msz (prefixed p items) ≤ msz items := by
    intro items
    induction items with
    | nil => simp [prefixed, msz]
    | cons kv rest ih =>
      simp only [prefixed, msz, List.filterMap_cons] at ih ⊢
      by_cases hk : p.isPrefixOf kv.1 = true
      · simp only [hk, ite_true, List.map_cons, List.sum_cons, List.length_drop]; omega
      · simp only [hk, Bool.false_eq_true, ite_false, List.map_cons, List.sum_cons]; omega
  intro items h
  induction items with
  | nil => simp at h
  | cons kv rest ih =>
    simp only [prefixed, msz, List.filterMap_cons] at ih hle ⊢
    have hl : p.length ≥ 1 := List.length_pos_iff.2 hp
    by_cases hk : p.isPrefixOf kv.1 = true
    · have := List.IsPrefix.length_le (List.isPrefixOf_iff_prefix.1 hk)
      simp only [hk, ite_true, List.map_cons, List.sum_cons, List.length_drop]
      have := hle rest; omega
    · simp only [hk] at h ⊢
      simp only [Bool.false_eq_true, ite_false, List.map_cons, List.sum_cons]
      obtain ⟨kw, hkw, hp'⟩ := h
      rcases List.mem_cons.1 hkw with e | hm
      · subst e; exact absurd hp' hk
      · have := ih ⟨kw, hm, hp'⟩; omega

theorem commonPrefix_prefix : ∀ (a b : List UInt8), commonPrefix a b <+: a ∧ commonPrefix a b <+: b
  | a :: as', b :: bs' => by
    unfold commonPrefix
    split
    · rename_i h; subst h
      have := commonPrefix_prefix as' bs'
      exact ⟨List.cons_prefix_cons.2 ⟨rfl, this.1⟩, List.cons_prefix_cons.2 ⟨rfl, this.2⟩⟩
    · exact ⟨List.nil_prefix, List.nil_prefix⟩
  | [], _ => by simp [commonPrefix]
  | _ :: _, [] => by simp [commonPrefix]

/-- The common prefix is a prefix of every key. -/
theorem listCommonPrefix_prefix : ∀ (ks : List (List UInt8)), ∀ k ∈ ks, listCommonPrefix ks <+: k
  | [], _, h => by simp at h
  | [xs], k, h => by simp at h; subst h; simp [listCommonPrefix]
  | xs :: ys :: rest, k, h => by
    unfold listCommonPrefix
    have ih := listCommonPrefix_prefix (commonPrefix xs ys :: rest)
    have hc := commonPrefix_prefix xs ys
    rcases List.mem_cons.1 h with e | h
    · subst e; exact (ih _ List.mem_cons_self).trans hc.1
    · rcases List.mem_cons.1 h with e | h
      · subst e; exact (ih _ List.mem_cons_self).trans hc.2
      · exact ih k (List.mem_cons_of_mem _ h)
termination_by ks => ks.length

/-- Wrap a node as it should appear in its parent: inline if its RLP
    encoding is < 32 bytes, else as a 32-byte keccak hash. -/
def nodeRef (node : Evm.Rlp.Item) : Evm.Rlp.Item :=
  let enc := Evm.Rlp.encode node
  if enc.size < 32 then node
  else .bytes (Evm.Crypto.keccak256Bytes enc)

/-- Build the root node for the given (nibble-key, value) pairs. The branch's child `i` is
    the trie of the keys under nibble `i` (`prefixed [i]`); keys are expected distinct (on a
    duplicate key, the last leaf wins). -/
def patricialise (items : List (List UInt8 × Bytes)) : Evm.Rlp.Item :=
  match items with
  | [] => .bytes Evm.Bytes.empty
  | [(k, v)] =>
    .list [.bytes (hexPrefix k true), .bytes v]
  | kv :: kw :: rest =>
    let common := listCommonPrefix ((kv :: kw :: rest).map Prod.fst)
    if hc : common.length > 0 then
      .list [.bytes (hexPrefix common false), nodeRef (patricialise (prefixed common (kv :: kw :: rest)))]
    else
      let children : List Evm.Rlp.Item := (List.range 16).map fun i =>
        let bucket := prefixed [UInt8.ofNat i] (kv :: kw :: rest)
        if hb : bucket = [] then .bytes Evm.Bytes.empty
        else nodeRef (patricialise bucket)
      .list (children ++ [.bytes (terminal (kv :: kw :: rest))])
termination_by msz items
decreasing_by
  · apply msz_prefixed_lt (List.ne_nil_of_length_pos hc)
    refine ⟨kv, List.mem_cons_self, ?_⟩
    exact List.isPrefixOf_iff_prefix.2
      (listCommonPrefix_prefix _ kv.1 (by simp))
  · apply msz_prefixed_lt (by simp)
    obtain ⟨kx, hkx⟩ := List.exists_mem_of_ne_nil _ hb
    obtain ⟨ky, hky, e⟩ := List.mem_filterMap.1 hkx
    refine ⟨ky, hky, ?_⟩
    cases h : ([UInt8.ofNat i].isPrefixOf ky.1) <;> simp_all

/-! ## Root -/

/-- Hash of the empty trie: `keccak256(rlp(empty bytes)) = keccak256(0x80)`.
    Equals `0x56e81f171bcc55a6ff8345e692c0f86e5b48e01b996cadc001622fb5e363b421`. -/
def emptyRootBytes : Bytes :=
  Evm.Crypto.keccak256Bytes (ByteArray.mk #[0x80])

def emptyRoot : Hash32 := Evm.U256.ofBytesBE emptyRootBytes

/-- Compute the trie root for the given (key, value) byte-string pairs.
    Empty input returns `emptyRoot`; otherwise the root is always
    `keccak256(rlp(rootNode))`, regardless of how short rlp(rootNode) is.
    -/
def root (items : List (Bytes × Bytes)) : Hash32 :=
  if items.isEmpty then emptyRoot
  else
    let nibbleItems := items.map fun (k, v) => (bytesToNibbles k, v)
    let rootNode := patricialise nibbleItems
    Evm.U256.ofBytesBE (Evm.Crypto.keccak256Bytes (Evm.Rlp.encode rootNode))

/-- Same as `root` but returning the raw 32 bytes. -/
def rootBytes (items : List (Bytes × Bytes)) : Bytes :=
  if items.isEmpty then emptyRootBytes
  else
    let nibbleItems := items.map fun (k, v) => (bytesToNibbles k, v)
    let rootNode := patricialise nibbleItems
    Evm.Crypto.keccak256Bytes (Evm.Rlp.encode rootNode)

end Evm.Trie

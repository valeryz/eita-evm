import Evm.Trie.Stack
import Evm.Frontier.StateRoot
import Std.Tactic.BVDecide

/-! # Trie.Frontier — subtrie references at a fixed depth, and how a block's writes update them

The per-block state root (`docs/state-snapshot-format.md`, v2: "The frontier") does not rebuild
the trie. It keeps, for every trie (the account trie and each large storage trie), the
**frontier**: the reference to every subtrie at nibble depth `d`. A block's writes dirty a
few of those subtries; the root worker rebuilds only them, from the contiguous leaves the
hashed-order snapshot holds under each dirty prefix, and recomputes the dense branches above
them up to the root.

This file is that algorithm's specification, written against `Evm.Trie.patricialise`:

* **F0, definitions.** `prefixed p items` (the leaves under prefix `p`, `p` stripped),
  `subRef p items` (the reference a parent branch holds for that subtrie), `DenseAbove d
  items` (every prefix shorter than `d` that has keys under it is a branch with two or more
  children), `refAt`/`assemble` (the dense branches over a frontier function), `FrontierOK`.
* **F1, locality** (`prefixed_update`, `subRef_update`): writes to keys outside prefix `p`
  leave the subtrie under `p` unchanged. A congruence: it never unfolds `patricialise`.
* **F2, update** (`frontierOK_update`, `frontierOK_step`, `refAt_congr`,
  `refAt_step_clean`): a frontier that was right before the block, recomputed on the dirty
  prefixes and kept on the clean ones, is right after it; a dense branch with no dirty prefix
  under it keeps its reference.
* **L2, decomposition** (`patricialise_assemble`): under `DenseAbove d`, the trie is the
  dense branches over its depth-`d` subtrie references. **Proved**, assuming `Keccak32`.
* **L1′, emission** (`buildFrontier`, `build_emits_frontier`): the depth-`d` stack builds of
  the sorted leaves' prefix runs are the frontier. Completeness is proved
  (`buildFrontier_complete`); soundness is **stated, `sorry`**.
* `Trie1.root_step`: one trie's incremental root after a block equals the root of its
  post-state leaves, from L2 and F2. **Proved.**
* **L4, two levels** (`stateRoot_two_levels`): the world-state root is the account trie
  over leaves carrying their storage tries' roots, in any order of distinct hashed keys
  (`patricialise_perm`, `rootBytes_perm`). **Proved.**
* **P2, the step from the layers' keys** (`frontierOK_step_agree`, `Trie1.root_step_agree`,
  `Trie1.root_rebuild`, `rootN_agree`): the anchors' incremental check steps over the keys of
  the layers above a verified anchor, the leaves agreeing outside them (`AgreeOutside`, from
  `Persist.Layered.applyAll_untouched_*`); a trie rebuilt whole keeps its root. **Proved.**
* **R, the refinement gap** (`layered_frontier_root_eq`): the check's two-level step
  (`Worker.step`), over the leaves the layered store composes (`Persist.Layered.viewRange_slot`/
  `_acct`, F3), yields the fork's `stateRootBytes` of the composed state. **Proved**, assuming
  `Keccak32`.
* The stack build's corollaries `rootBytes_eq` and `build_split` are proved from
  `Stack.build_eq_patricialise_at` (L1).

`patricialise` is total (L0, `Evm.Trie`), so all of this unfolds it. What is left: L1 (the
stack build's frame invariant, `Trie/Stack.lean`) and L1′ soundness (L1 at base `d` plus the
contiguity of a prefix's run in sorted leaves). The one assumption, `Keccak32` (Keccak
returns 32 bytes; the FFI is `opaque`), is the run-time "32-byte references" check. At run
time the unproved steps keep their checks: the header root at every anchor, `DenseAbove` on
every recomputed dense branch, 32-byte references, and the resume self-check.

`src/state/root.lisp` mirrors F0 one to one (`frontier-subref` = `subRef`, `dense-above-p` =
`DenseAbove`, `assemble` = `assemble` over `refAt`), as it mirrors `Trie.Stack`;
`tests/frontier.lisp` checks them against `eita.mpt:trie-root`, over random tries and over a
v2 snapshot's key ranges as blocks of writes arrive (the clean prefixes kept, F2), and the
incremental check (`incremental-root`, `Worker.step`) against the full pass over stacks. -/

namespace Evm.Trie.Frontier
open Evm Evm.Trie Evm.Trie.Stack

/-- The leaves of one trie: nibble keys and their values, `patricialise`'s input. -/
abbrev Items := List (List UInt8 × Bytes)

/-! ## F0 — definitions -/

/-- The reference a parent branch holds for the subtrie under `p` (`Trie.prefixed`, the
    leaves under `p` with `p` stripped): `emptyItem` when no key has the prefix (thirty-two
    zero bytes in the frontier files), else `nodeRef` of the subtrie — `patricialise`'s own
    branch child. -/
def subRef (p : List UInt8) (items : Items) : Rlp.Item :=
  if prefixed p items = [] then emptyItem else nodeRef (patricialise (prefixed p items))

/-- Every prefix shorter than `d` that has keys under it is a branch with two or more children:
    for every key and every level `j < d`, another key shares its first `j` nibbles and differs
    in nibble `j`. Checked at run time on every dense branch the worker recomputes. -/
def DenseAbove (d : Nat) (items : Items) : Prop :=
  ∀ kv ∈ items, ∀ j < d, ∃ kw ∈ items, kw.1.take j = kv.1.take j ∧ nib kw.1 j ≠ nib kv.1 j

instance (d : Nat) (items : Items) : Decidable (DenseAbove d items) := by
  unfold DenseAbove; infer_instance

/-- An absent child (`emptyItem`). -/
def isEmptyRef : Rlp.Item → Bool
  | .bytes b => b.size == 0
  | .list _ => false

/-- The reference at prefix `q`, `n` levels above the frontier `F`: `F q` at the frontier;
    above it, the branch over its 16 children, referenced, or `emptyItem` when every child is
    absent. -/
def refAt (F : List UInt8 → Rlp.Item) : Nat → List UInt8 → Rlp.Item
  | 0, q => F q
  | n + 1, q =>
    let cs := (List.range 16).map fun i => refAt F n (q ++ [UInt8.ofNat i])
    if cs.all isEmptyRef then emptyItem else nodeRef (.list (cs ++ [emptyItem]))

/-- The root node of a trie with frontier depth `d ≥ 1`: the branch over the references one
    level down (the root is hashed whole, never referenced). -/
def assemble (d : Nat) (F : List UInt8 → Rlp.Item) : Rlp.Item :=
  .list (((List.range 16).map fun i => refAt F (d - 1) [UInt8.ofNat i]) ++ [emptyItem])

/-- `F` is the depth-`d` frontier of `items`. -/
def FrontierOK (d : Nat) (F : List UInt8 → Rlp.Item) (items : Items) : Prop :=
  ∀ p : List UInt8, p.length = d → F p = subRef p items

/-- A block's writes to one trie: per key its post value, `none` when the key leaves the trie
    (a slot set to 0, an account removed). -/
abbrev Writes := List (List UInt8 × Option Bytes)

/-- Key `k` is written. -/
def written (D : Writes) (k : List UInt8) : Bool := D.any (·.1 == k)

/-- The leaves after the writes: the unwritten leaves in their order, then the written keys
    that stay in the trie. -/
def update (items : Items) (D : Writes) : Items :=
  items.filter (fun kv => !written D kv.1) ++ D.filterMap fun w => w.2.map (w.1, ·)

/-- Prefix `p` is dirty: a written key lies under it. -/
def dirty (D : Writes) (p : List UInt8) : Bool := D.any fun w => p.isPrefixOf w.1

/-! ## F1 — locality -/

theorem prefixed_append (p : List UInt8) (a b : Items) :
    prefixed p (a ++ b) = prefixed p a ++ prefixed p b := by
  simp [prefixed, List.filterMap_append]

/-- No leaf of `xs` is under `p`: nothing is prefixed. -/
theorem prefixed_eq_nil {p : List UInt8} {xs : Items} (h : ∀ kv ∈ xs, p.isPrefixOf kv.1 = false) :
    prefixed p xs = [] := by
  induction xs with
  | nil => rfl
  | cons kv xs ih =>
    simp only [prefixed, List.filterMap_cons] at ih ⊢
    rw [h kv List.mem_cons_self]
    exact ih fun kv' hm => h kv' (List.mem_cons_of_mem _ hm)

/-- Removing leaves that are not under `p` does not change what is under `p`. -/
theorem prefixed_filter {p : List UInt8} {xs : Items} {f : List UInt8 × Bytes → Bool}
    (h : ∀ kv ∈ xs, f kv = false → p.isPrefixOf kv.1 = false) :
    prefixed p (xs.filter f) = prefixed p xs := by
  induction xs with
  | nil => rfl
  | cons kv xs ih =>
    have ih' := ih fun kv' hm => h kv' (List.mem_cons_of_mem _ hm)
    by_cases hf : f kv = true
    · simp only [List.filter_cons, hf, ite_true, prefixed, List.filterMap_cons] at ih' ⊢
      rw [ih']
    · have hf' : f kv = false := by simpa using hf
      have hp := h kv List.mem_cons_self hf'
      simp only [List.filter_cons, hf', prefixed, List.filterMap_cons, hp] at ih' ⊢
      simpa using ih'

/-- **F1.** A block's writes outside prefix `p` leave the leaves under `p` as they were. -/
theorem prefixed_update (p : List UInt8) (items : Items) (D : Writes) (hclean : dirty D p = false) :
    prefixed p (update items D) = prefixed p items := by
  have hD : ∀ w ∈ D, p.isPrefixOf w.1 = false := by
    intro w hw
    have := hclean
    simp only [dirty, List.any_eq_false] at this
    cases h : p.isPrefixOf w.1
    · rfl
    · exact absurd h (this w hw)
  rw [update, prefixed_append]
  have h2 : prefixed p (D.filterMap fun w => w.2.map (w.1, ·)) = [] := by
    apply prefixed_eq_nil
    intro kv hkv
    obtain ⟨w, hw, hwkv⟩ := List.mem_filterMap.1 hkv
    cases hw2 : w.2 with
    | none => simp [hw2] at hwkv
    | some v =>
      simp only [hw2, Option.map_some, Option.some.injEq] at hwkv
      subst hwkv
      exact hD w hw
  rw [h2, List.append_nil]
  apply prefixed_filter
  intro kv _ hf
  have hw : written D kv.1 = true := by simpa using hf
  simp only [written, List.any_eq_true, beq_iff_eq] at hw
  obtain ⟨w, hwD, hwk⟩ := hw
  rw [← hwk]; exact hD w hwD

/-- **F1.** The reference to a clean subtrie is unchanged. -/
theorem subRef_update (p : List UInt8) (items : Items) (D : Writes) (hclean : dirty D p = false) :
    subRef p (update items D) = subRef p items := by
  unfold subRef; rw [prefixed_update p items D hclean]

/-! ## F2 — the frontier update -/

/-- **F2.** A right frontier, recomputed over the post-state on the dirty prefixes and kept on
    the clean ones, is the post-state's frontier. -/
theorem frontierOK_update {d : Nat} {F F' : List UInt8 → Rlp.Item} {items : Items} {D : Writes}
    (hF : FrontierOK d F items)
    (hclean : ∀ p, p.length = d → dirty D p = false → F' p = F p)
    (hdirty : ∀ p, p.length = d → dirty D p = true → F' p = subRef p (update items D)) :
    FrontierOK d F' (update items D) := by
  intro p hp
  cases hd : dirty D p
  · rw [hclean p hp hd, hF p hp, subRef_update p items D hd]
  · exact hdirty p hp hd

/-- The worker's step on one frontier: the dirty prefixes rebuilt from the post-state's leaves,
    the clean ones kept. -/
def stepFrontier (F : List UInt8 → Rlp.Item) (post : Items) (D : Writes) : List UInt8 → Rlp.Item :=
  fun p => if dirty D p then subRef p post else F p

theorem frontierOK_step {d : Nat} {F : List UInt8 → Rlp.Item} {items : Items} {D : Writes}
    (hF : FrontierOK d F items) : FrontierOK d (stepFrontier F (update items D) D) (update items D) :=
  frontierOK_update hF (fun p _ h => by simp [stepFrontier, h]) (fun p _ h => by simp [stepFrontier, h])

/-- A dense reference depends only on the frontier entries under it: the worker recomputes only
    the dense branches above changed entries. -/
theorem refAt_congr {F F' : List UInt8 → Rlp.Item} :
    ∀ (n : Nat) (q : List UInt8), (∀ p, q <+: p → p.length = q.length + n → F' p = F p) →
      refAt F' n q = refAt F n q
  | 0, q, h => h q (List.prefix_refl q) rfl
  | n + 1, q, h => by
    have hc : ∀ i, refAt F' n (q ++ [UInt8.ofNat i]) = refAt F n (q ++ [UInt8.ofNat i]) :=
      fun i => refAt_congr n _ fun p hp hl =>
        h p ((List.prefix_append q _).trans hp) (by simp at hl; omega)
    simp only [refAt, hc]

/-- `assemble` reads the frontier only at depth `d`. -/
theorem assemble_congr {d : Nat} {F F' : List UInt8 → Rlp.Item} (hd : 0 < d)
    (h : ∀ p, p.length = d → F' p = F p) : assemble d F' = assemble d F := by
  unfold assemble
  have hc : ∀ i, refAt F' (d - 1) [UInt8.ofNat i] = refAt F (d - 1) [UInt8.ofNat i] := by
    intro i
    apply refAt_congr
    intro p _ hl
    exact h p (by simp at hl; omega)
  simp only [hc]

/-- A prefix under a clean prefix is clean. -/
theorem dirty_mono {D : Writes} {q p : List UInt8} (hq : dirty D q = false) (hqp : q <+: p) :
    dirty D p = false := by
  simp only [dirty, List.any_eq_false] at hq ⊢
  intro w hw hpw
  have : p <+: w.1 := by simpa using hpw
  exact hq w hw (by simpa using hqp.trans this)

/-- The step keeps every dense reference with no write under it. -/
theorem refAt_step_clean {F : List UInt8 → Rlp.Item} {post : Items} {D : Writes} (n : Nat)
    {q : List UInt8} (hq : dirty D q = false) :
    refAt (stepFrontier F post D) n q = refAt F n q :=
  refAt_congr n q fun p hp _ => by simp [stepFrontier, dirty_mono hq hp]

/-- Keys of one length `n`, distinct, every element a nibble. -/
def WellFormed (n : Nat) (items : Items) : Prop :=
  (∀ kv ∈ items, kv.1.length = n ∧ ∀ x ∈ kv.1, x < 16) ∧ (items.map (·.1)).Nodup

/-! ## L0 — facts about the total trie spec

`patricialise` is total (`Evm.Trie`, recursion on `msz`), so these unfold it. -/

/-- Keccak-256 returns 32 bytes. An assumption about the FFI (`Crypto.keccak256Bytes` is
    `opaque`), checked at run time ("32-byte references"); L2 needs it so that a hashed
    reference never reads as an absent child (`isEmptyRef`). -/
def Keccak32 : Prop := ∀ b, (Evm.Crypto.keccak256Bytes b).size = 32

theorem prefixed_nil (items : Items) : prefixed [] items = items := by
  simp [prefixed]

theorem isPrefixOf_append_iff (q r k : List UInt8) :
    (q ++ r).isPrefixOf k = (q.isPrefixOf k && r.isPrefixOf (k.drop q.length)) := by
  apply Bool.eq_iff_iff.2
  simp only [List.isPrefixOf_iff_prefix, Bool.and_eq_true]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨⟨r ++ t, by simp⟩, ⟨t, by simp⟩⟩
  · rintro ⟨⟨t, rfl⟩, ⟨u, hu⟩⟩
    simp at hu
    exact ⟨u, by simp [hu]⟩

/-- The leaves under `q ++ r` are those under `r` of the leaves under `q`. -/
theorem prefixed_append' (q r : List UInt8) (items : Items) :
    prefixed (q ++ r) items = prefixed r (prefixed q items) := by
  unfold prefixed
  rw [List.filterMap_filterMap]
  congr 1; funext kv
  rw [isPrefixOf_append_iff]
  cases hq : q.isPrefixOf kv.1 <;> cases hr : r.isPrefixOf (kv.1.drop q.length) <;>
    simp_all [List.drop_drop, -List.isPrefixOf_iff_prefix]

theorem mem_prefixed {p : List UInt8} {items : Items} {kv : List UInt8 × Bytes} (hkv : kv ∈ items)
    (hp : p <+: kv.1) : (kv.1.drop p.length, kv.2) ∈ prefixed p items :=
  List.mem_filterMap.2 ⟨kv, hkv, by simp [List.isPrefixOf_iff_prefix.2 hp]⟩

theorem of_mem_prefixed {p : List UInt8} {items : Items} {y : List UInt8 × Bytes}
    (hy : y ∈ prefixed p items) : ∃ kv ∈ items, p <+: kv.1 ∧ y = (kv.1.drop p.length, kv.2) := by
  obtain ⟨kv, hkv, h⟩ := List.mem_filterMap.1 hy
  by_cases hp : p.isPrefixOf kv.1 = true
  · simp only [hp, ite_true, Option.some.injEq] at h
    exact ⟨kv, hkv, List.isPrefixOf_iff_prefix.1 hp, h.symm⟩
  · simp [hp] at h

/-- `patricialise` on two or more leaves, unfolded. -/
theorem patricialise_ge2 (l : Items) (h : 2 ≤ l.length) :
    patricialise l =
      if (listCommonPrefix (l.map Prod.fst)).length > 0 then
        .list [.bytes (hexPrefix (listCommonPrefix (l.map Prod.fst)) false),
          nodeRef (patricialise (prefixed (listCommonPrefix (l.map Prod.fst)) l))]
      else .list (((List.range 16).map fun i =>
          if prefixed [UInt8.ofNat i] l = [] then emptyItem
          else nodeRef (patricialise (prefixed [UInt8.ofNat i] l))) ++ [.bytes (terminal l)]) := by
  match l, h with
  | a :: b :: rest, _ => rw [patricialise]; simp only [dite_eq_ite]; rfl

theorem patricialise_isList {l : Items} (hne : l ≠ []) : ∃ xs, patricialise l = .list xs := by
  match l, hne with
  | [(k, v)], _ => exact ⟨_, by rw [patricialise]⟩
  | a :: b :: rest, _ =>
    rw [patricialise_ge2 _ (by simp)]
    split
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩

theorem isEmptyRef_nodeRef_patricialise (hk : Keccak32) {l : Items} (hne : l ≠ []) :
    isEmptyRef (nodeRef (patricialise l)) = false := by
  obtain ⟨xs, hx⟩ := patricialise_isList hne
  rw [hx, nodeRef]
  split
  · rfl
  · simp only [isEmptyRef, hk _]; rfl

/-- Two keys that differ in their first nibble leave no common prefix. -/
theorem lcp_eq_nil {ks : List (List UInt8)} {a b : List UInt8} (ha : a ∈ ks) (hb : b ∈ ks)
    (hab : nib a 0 ≠ nib b 0) : listCommonPrefix ks = [] := by
  have pa := listCommonPrefix_prefix ks a ha
  have pb := listCommonPrefix_prefix ks b hb
  cases h : listCommonPrefix ks with
  | nil => rfl
  | cons x t =>
    rw [h] at pa pb
    obtain ⟨u, rfl⟩ := pa
    obtain ⟨w, rfl⟩ := pb
    simp [nib] at hab

theorem two_le_length {α : Type} {l : List α} {a b : α} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) :
    2 ≤ l.length := by
  match l with
  | [] => simp at ha
  | [c] => simp at ha hb; exact absurd (ha.trans hb.symm) hab
  | _ :: _ :: _ => simp

theorem nib_drop (k : List UInt8) (j : Nat) : nib (k.drop j) 0 = nib k j := by
  unfold nib
  simp [List.getD_eq_getElem?_getD]

/-- Under `DenseAbove d`, a non-empty subtrie at a prefix shorter than `d` is the branch over
    its 16 sub-prefixes' references. -/
theorem patricialise_prefixed_branch {d n : Nat} {items : Items} (hwf : WellFormed n items)
    (hdn : d ≤ n) (hdense : DenseAbove d items) {q : List UInt8} (hq : q.length < d)
    (hne : prefixed q items ≠ []) :
    patricialise (prefixed q items) =
      .list (((List.range 16).map fun i => subRef (q ++ [UInt8.ofNat i]) items) ++ [emptyItem]) := by
  obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ hne
  obtain ⟨kv, hkv, hpre, -⟩ := of_mem_prefixed hy
  obtain ⟨kw, hkw, htake, hnib⟩ := hdense kv hkv q.length hq
  have hqw : q <+: kw.1 := by
    rw [List.prefix_iff_eq_take] at hpre ⊢; rw [htake]; exact hpre
  have hlcp : listCommonPrefix ((prefixed q items).map Prod.fst) = [] :=
    lcp_eq_nil (List.mem_map_of_mem (mem_prefixed hkv hpre))
      (List.mem_map_of_mem (mem_prefixed hkw hqw)) (by simp only [nib_drop]; exact hnib.symm)
  have h2 : 2 ≤ (prefixed q items).length :=
    two_le_length (mem_prefixed hkv hpre) (mem_prefixed hkw hqw) (by
      intro e; apply hnib; have := congrArg (fun x => nib x.1 0) e
      simp only [nib_drop] at this; exact this.symm)
  have hterm : terminal (prefixed q items) = Bytes.empty := by
    have : (prefixed q items).filter (·.1.isEmpty) = [] := by
      rw [List.filter_eq_nil_iff]
      intro y hy
      obtain ⟨kx, hkx, _, rfl⟩ := of_mem_prefixed hy
      have := (hwf.1 kx hkx).1
      simp only [List.isEmpty_iff, List.drop_eq_nil_iff]; omega
    simp [terminal, this]
  rw [patricialise_ge2 _ h2, hlcp]
  simp only [List.length_nil, gt_iff_lt, Nat.lt_irrefl, ite_false, hterm, subRef, prefixed_append']
  rfl

theorem refAt_subRef {d n : Nat} {items : Items} (hk : Keccak32) (hwf : WellFormed n items)
    (hdn : d ≤ n) (hdense : DenseAbove d items) : ∀ (m : Nat) (q : List UInt8),
      q.length + m = d → refAt (fun p => subRef p items) m q = subRef q items
  | 0, q, _ => rfl
  | m + 1, q, hqm => by
    have ih : ∀ i, refAt (fun p => subRef p items) m (q ++ [UInt8.ofNat i]) =
        subRef (q ++ [UInt8.ofNat i]) items :=
      fun i => refAt_subRef hk hwf hdn hdense m _ (by simp; omega)
    simp only [refAt, ih]
    by_cases hne : prefixed q items = []
    · have hc : ∀ i, subRef (q ++ [UInt8.ofNat i]) items = emptyItem := by
        intro i; rw [subRef, prefixed_append', hne]; simp [prefixed]
      have hall : ((List.range 16).map fun i => subRef (q ++ [UInt8.ofNat i]) items).all
          isEmptyRef = true := List.all_eq_true.2 fun x hx => by
        obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx; rw [hc]; rfl
      rw [hall]
      simp only [↓reduceIte, subRef, hne]
    · obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ hne
      obtain ⟨kv, hkv, hpre, -⟩ := of_mem_prefixed hy
      have hlen := (hwf.1 kv hkv).1
      obtain ⟨x, t, hxt⟩ : ∃ x t, kv.1.drop q.length = x :: t := by
        cases h : kv.1.drop q.length with
        | nil => simp [List.drop_eq_nil_iff] at h; omega
        | cons x t => exact ⟨x, t, rfl⟩
      have hxd : x ∈ kv.1.drop q.length := by rw [hxt]; simp
      have hx16 : x < 16 := (hwf.1 kv hkv).2 x (List.mem_of_mem_drop hxd)
      have hpre' : q ++ [x] <+: kv.1 := by
        rw [← List.prefix_iff_eq_append.1 hpre, hxt]; simp
      have hall : ((List.range 16).map fun i => subRef (q ++ [UInt8.ofNat i]) items).all
          isEmptyRef = false := by
        rw [List.all_eq_false]
        refine ⟨subRef (q ++ [UInt8.ofNat x.toNat]) items,
          List.mem_map_of_mem (List.mem_range.2 (by simpa [UInt8.lt_iff_toNat_lt] using hx16)), ?_⟩
        have hne' : prefixed (q ++ [x]) items ≠ [] :=
          List.ne_nil_of_mem (mem_prefixed hkv hpre')
        simp only [UInt8.ofNat_toNat, subRef, hne', ite_false,
          isEmptyRef_nodeRef_patricialise hk hne']
        simp
      rw [hall]
      conv => rhs; rw [subRef]
      simp only [Bool.false_eq_true, ↓reduceIte, hne]
      rw [patricialise_prefixed_branch hwf hdn hdense (by omega) hne]

/-- **L2.** Under `DenseAbove d`, the trie is the dense branches over its depth-`d` subtrie
    references. Assumes `Keccak32`: a hashed reference is never `""`. -/
theorem patricialise_assemble (hk : Keccak32) (d n : Nat) (items : Items) (hwf : WellFormed n items)
    (hd : 0 < d) (hdn : d ≤ n) (hne : items ≠ []) (hdense : DenseAbove d items) :
    patricialise items = assemble d (fun p => subRef p items) := by
  have hb := patricialise_prefixed_branch hwf hdn hdense (q := []) (by simp; omega)
    (by rwa [prefixed_nil])
  rw [prefixed_nil] at hb
  rw [hb, assemble]
  congr 2
  apply List.map_congr_left
  intro i _
  rw [refAt_subRef hk hwf hdn hdense (d - 1) [UInt8.ofNat i] (by simp; omega)]
  rfl

/-! ## One trie: the incremental root -/

/-- The root of a trie over nibble keys (`Evm.Trie.rootBytes` after `bytesToNibbles`). -/
def rootN (items : Items) : Bytes :=
  if items.isEmpty then emptyRootBytes
  else Evm.Crypto.keccak256Bytes (Rlp.encode (patricialise items))

/-- One trie as the worker holds it: its frontier depth (`0`: no frontier, rebuilt whole) and
    its frontier. -/
structure Trie1 where
  d : Nat
  F : List UInt8 → Rlp.Item

/-- The worker's root of one trie: the dense levels over the frontier when `DenseAbove` holds
    (checked on the post-state), else the whole rebuild (`d = 0`, or the fallback that re-lays
    the trie at a lower depth). -/
def Trie1.root (t : Trie1) (post : Items) : Bytes :=
  if t.d ≠ 0 ∧ post ≠ [] ∧ DenseAbove t.d post then
    Evm.Crypto.keccak256Bytes (Rlp.encode (assemble t.d t.F))
  else rootN post

/-- One block on one trie: the frontier stepped over the post-state's leaves. -/
def Trie1.step (t : Trie1) (post : Items) (D : Writes) : Trie1 := { t with F := stepFrontier t.F post D }

/-- **The incremental root of one trie** equals the root of its post-state leaves, from a right
    frontier (F2 and L2). -/
theorem Trie1.root_step (hk : Keccak32) (t : Trie1) (n : Nat) (items : Items) (D : Writes)
    (hF : FrontierOK t.d t.F items) (hwf : WellFormed n (update items D)) (hdn : t.d ≤ n) :
    (t.step (update items D) D).root (update items D) = rootN (update items D) := by
  unfold Trie1.root Trie1.step
  simp only
  split
  · rename_i h
    obtain ⟨hd0, hne, hdense⟩ := h
    have hok := frontierOK_step (D := D) hF
    rw [assemble_congr (F := fun p => subRef p (update items D)) (Nat.pos_of_ne_zero hd0) hok,
      ← patricialise_assemble hk t.d n _ hwf (Nat.pos_of_ne_zero hd0) hdn hne hdense]
    have : (update items D).isEmpty = false := by
      cases h : update items D with
      | nil => exact absurd h hne
      | cons _ _ => rfl
    simp [rootN, this]
  · rfl

/-! ## L1′ — what the streaming build emits at depth `d` -/

/-- The leaves, in their order, cut into runs of equal first `d` nibbles (in a sorted list
    each prefix's leaves are one contiguous run: one `storage.dat` / `accounts.dat` range). -/
def runs (d : Nat) : Items → List (List UInt8 × Items)
  | [] => []
  | kv :: rest =>
    match runs d rest with
    | (p, r) :: gs =>
      if kv.1.take d = p then (p, kv :: r) :: gs else (kv.1.take d, [kv]) :: (p, r) :: gs
    | [] => [(kv.1.take d, [kv])]

/-- The frontier the converter, a promotion and the compaction's in-pass root emit at depth
    `d`: per run, the depth-`d` stack build of its leaves, referenced. -/
def buildFrontier (d : Nat) (items : Items) : List (List UInt8 × Rlp.Item) :=
  (runs d items).map fun g =>
    (g.1, match build d g.2 with
          | none => emptyItem
          | some node => nodeRef node)

theorem runs_cover (d : Nat) : ∀ (items : Items), ∀ kv ∈ items,
    ∃ g ∈ runs d items, g.1 = kv.1.take d ∧ kv ∈ g.2
  | [], kv, h => by simp at h
  | kw :: rest, kv, h => by
    have ih := runs_cover d rest
    simp only [runs]
    split
    · rename_i p r gs heq
      rw [heq] at ih
      by_cases hk : kw.1.take d = p
      · simp only [hk, ite_true]
        rcases List.mem_cons.1 h with e | hm
        · subst e; exact ⟨(p, kv :: r), List.mem_cons_self, hk.symm, List.mem_cons_self⟩
        · obtain ⟨g, hg, hg1, hg2⟩ := ih kv hm
          rcases List.mem_cons.1 hg with e | hg'
          · subst e; exact ⟨_, List.mem_cons_self, hg1, List.mem_cons_of_mem _ hg2⟩
          · exact ⟨g, List.mem_cons_of_mem _ hg', hg1, hg2⟩
      · simp only [hk, ite_false]
        rcases List.mem_cons.1 h with e | hm
        · subst e; exact ⟨_, List.mem_cons_self, rfl, List.mem_cons_self⟩
        · obtain ⟨g, hg, hg1, hg2⟩ := ih kv hm
          exact ⟨g, List.mem_cons_of_mem _ hg, hg1, hg2⟩
    · rename_i heq
      rw [heq] at ih
      rcases List.mem_cons.1 h with e | hm
      · subst e; exact ⟨_, List.mem_cons_self, rfl, List.mem_cons_self⟩
      · obtain ⟨g, hg, _, _⟩ := ih kv hm; simp at hg

/-- **L1′, completeness** (proved): every depth-`d` prefix with keys under it gets an entry. -/
theorem buildFrontier_complete (d : Nat) (items : Items) (p : List UInt8) (hp : p.length = d)
    (hne : prefixed p items ≠ []) : ∃ e ∈ buildFrontier d items, e.1 = p := by
  obtain ⟨kw, hkw⟩ := List.exists_mem_of_ne_nil _ hne
  obtain ⟨kv, hkv, hkvw⟩ := List.mem_filterMap.1 hkw
  have hpre : p <+: kv.1 := by
    cases h : p.isPrefixOf kv.1
    · simp [h] at hkvw
    · simpa using h
  obtain ⟨g, hg, hg1, _⟩ := runs_cover d items kv hkv
  refine ⟨_, List.mem_map_of_mem hg, ?_⟩
  simp only [hg1]
  rw [← hp]; exact (List.prefix_iff_eq_take.1 hpre).symm

/-- **L1′, soundness.** Over sorted leaves, every emitted entry is the frontier's reference:
    the stack build of a prefix's run at base `d` is the subtrie under that prefix.
    `sorry`: it follows from `Stack.build_eq_patricialise_at` (L1, `sorry`) once a run of
    `runs d` over sorted leaves is shown to hold every leaf under its prefix (not yet proved). -/
theorem build_emits_frontier (d n : Nat) (items : Items) (h : SortedKeys 0 n items)
    (hnib : ∀ kv ∈ items, ∀ x ∈ kv.1, x < 16) (hdn : d ≤ n) :
    ∀ e ∈ buildFrontier d items, e.2 = subRef e.1 items := by
  sorry

/-! ## Order independence over distinct keys (for L4) -/

theorem commonPrefix_prefix_iff : ∀ (c a b : List UInt8),
    c <+: commonPrefix a b ↔ c <+: a ∧ c <+: b
  | [], _, _ => by simp
  | x :: c, a :: as', b :: bs' => by
    have ih := commonPrefix_prefix_iff c as' bs'
    unfold commonPrefix
    by_cases h : a = b
    · subst h; simp only [ite_true, List.cons_prefix_cons, ih]
      exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h1, h3⟩, fun ⟨⟨h1, h2⟩, _, h3⟩ => ⟨h1, h2, h3⟩⟩
    · simp only [h, ite_false, List.prefix_nil, List.cons_prefix_cons]
      constructor
      · intro e; cases e
      · rintro ⟨⟨rfl, -⟩, ⟨e, -⟩⟩; exact absurd e h
  | x :: c, [], b => by simp [commonPrefix]
  | x :: c, a :: as', [] => by simp [commonPrefix]

theorem listCommonPrefix_prefix_iff (c : List UInt8) : ∀ (ks : List (List UInt8)), ks ≠ [] →
    (c <+: listCommonPrefix ks ↔ ∀ k ∈ ks, c <+: k)
  | [], h => absurd rfl h
  | [xs], _ => by simp [listCommonPrefix]
  | xs :: ys :: rest, _ => by
    unfold listCommonPrefix
    rw [listCommonPrefix_prefix_iff c (commonPrefix xs ys :: rest) (by simp)]
    simp only [List.mem_cons, forall_eq_or_imp, commonPrefix_prefix_iff, and_assoc]
termination_by ks => ks.length

theorem lcp_perm {ks ks' : List (List UInt8)} (hp : ks.Perm ks') :
    listCommonPrefix ks = listCommonPrefix ks' := by
  cases ks with
  | nil => rw [hp.nil_eq]
  | cons k ks =>
    have hne' : ks' ≠ [] := fun h => by rw [h] at hp; exact List.cons_ne_nil _ _ hp.eq_nil
    have h1 := (listCommonPrefix_prefix_iff (listCommonPrefix (k :: ks)) ks' hne').2
      fun x hx => listCommonPrefix_prefix _ x (hp.mem_iff.2 hx)
    have h2 := (listCommonPrefix_prefix_iff (listCommonPrefix ks') (k :: ks) (by simp)).2
      fun x hx => listCommonPrefix_prefix _ x (hp.mem_iff.1 hx)
    exact h1.eq_of_length (Nat.le_antisymm h1.length_le h2.length_le)

theorem nodup_prefixed {p : List UInt8} : ∀ {l : Items}, (l.map (·.1)).Nodup →
    ((prefixed p l).map (·.1)).Nodup := by
  intro l
  induction l with
  | nil => simp [prefixed]
  | cons kv rest ih =>
    intro hnd
    simp only [List.map_cons, List.nodup_cons] at hnd
    have ih' := ih hnd.2
    simp only [prefixed, List.filterMap_cons] at ih' ⊢
    by_cases hpv : p.isPrefixOf kv.1 = true
    · simp only [hpv, ite_true, List.map_cons, List.nodup_cons]
      refine ⟨?_, ih'⟩
      intro hm
      obtain ⟨y, hy, hy1⟩ := List.mem_map.1 hm
      obtain ⟨kw, hkw, hpw, rfl⟩ := of_mem_prefixed (p := p) (items := rest) hy
      apply hnd.1
      have e1 := List.prefix_iff_eq_append.1 hpw
      have e2 := List.prefix_iff_eq_append.1 (List.isPrefixOf_iff_prefix.1 hpv)
      simp only at hy1
      rw [← e2, ← hy1, e1]
      exact List.mem_map_of_mem hkw
    · simp only [hpv, Bool.false_eq_true, ite_false]; exact ih'

theorem prefixed_perm {p : List UInt8} {l l' : Items} (hp : l.Perm l') :
    (prefixed p l).Perm (prefixed p l') := hp.filterMap _

theorem perm_eq_of_length_le_one {α : Type} {l l' : List α} (hp : l.Perm l') (h : l.length ≤ 1) :
    l = l' := by
  match l, h with
  | [], _ => exact hp.nil_eq
  | [x], _ => exact (List.perm_singleton.1 hp.symm).symm

theorem terminal_perm {l l' : Items} (hp : l.Perm l') (hnd : (l.map (·.1)).Nodup) :
    terminal l = terminal l' := by
  unfold terminal
  have hf := hp.filter (fun kv => kv.1.isEmpty)
  have hnd' : ((l.filter (·.1.isEmpty)).map (·.1)).Nodup :=
    hnd.sublist ((List.filter_sublist).map _)
  have hall : ∀ kv ∈ l.filter (·.1.isEmpty), kv.1 = [] := by
    intro kv h; simpa using (List.mem_filter.1 h).2
  have hle : (l.filter (·.1.isEmpty)).length ≤ 1 := by
    match hm : l.filter (·.1.isEmpty) with
    | [] => rw [hm]; simp
    | [_] => rw [hm]; simp
    | a :: b :: _ =>
      rw [hm] at hnd' hall
      have := hall a (by simp); have := hall b (by simp)
      simp_all
  rw [perm_eq_of_length_le_one hf hle]

/-- `patricialise` does not depend on the order of distinct keys. -/
theorem patricialise_perm (l l' : Items) (hp : l.Perm l') (hnd : (l.map (·.1)).Nodup) :
    patricialise l = patricialise l' := by
  suffices H : ∀ N, ∀ l l' : Items, msz l < N → l.Perm l' → (l.map (·.1)).Nodup →
      patricialise l = patricialise l' from H _ l l' (Nat.lt_succ_self _) hp hnd
  intro N
  induction N with
  | zero => intros; omega
  | succ N ih =>
    intro l l' hlt hp hnd
    match l, hp, hlt, hnd with
    | [], hp, _, _ => rw [hp.nil_eq]
    | [x], hp, _, _ => rw [List.perm_singleton.1 hp.symm]
    | a :: b :: rest, hp, hlt, hnd =>
      have h2' : 2 ≤ l'.length := by rw [← hp.length_eq]; simp
      rw [patricialise_ge2 _ (by simp), patricialise_ge2 _ h2', ← lcp_perm (hp.map _)]
      split
      · rename_i hc
        rw [ih _ _ (by
            have := msz_prefixed_lt (items := a :: b :: rest) (List.ne_nil_of_length_pos hc)
              ⟨a, List.mem_cons_self, List.isPrefixOf_iff_prefix.2
                (listCommonPrefix_prefix _ a.1 (by simp))⟩
            omega) (prefixed_perm hp) (nodup_prefixed hnd)]
      · rw [terminal_perm hp hnd]
        congr 3
        funext i
        by_cases he : prefixed [UInt8.ofNat i] (a :: b :: rest) = []
        · have he' : prefixed [UInt8.ofNat i] l' = [] := by
            have := (prefixed_perm (p := [UInt8.ofNat i]) hp).length_eq
            rw [he] at this; exact List.eq_nil_of_length_eq_zero this.symm
          simp only [he, he', ↓reduceIte]
        · have he' : prefixed [UInt8.ofNat i] l' ≠ [] := by
            intro h'; apply he
            have := (prefixed_perm (p := [UInt8.ofNat i]) hp).length_eq
            rw [h'] at this; exact List.eq_nil_of_length_eq_zero this
          simp only [he, he', ↓reduceIte]
          rw [ih _ _ (by
              obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ he
              obtain ⟨kv, hkv, hpre, -⟩ := of_mem_prefixed hy
              have := msz_prefixed_lt (p := [UInt8.ofNat i]) (by simp)
                ⟨kv, hkv, List.isPrefixOf_iff_prefix.2 hpre⟩
              omega) (prefixed_perm hp) (nodup_prefixed hnd)]

/-! ## Bytes and nibbles -/

theorem nibblesOf_join (x : UInt8) : ((x >>> 4) <<< 4) ||| (x &&& 0x0f) = x := by
  bv_decide

theorem packList_flatMap : ∀ xs : List UInt8, packList (xs.flatMap nibblesOf) = xs
  | [] => rfl
  | x :: xs => by
    simp only [List.flatMap_cons, nibblesOf, List.cons_append, List.nil_append, packList,
      nibblesOf_join, packList_flatMap xs]

theorem bytesToNibbles_injective : Function.Injective bytesToNibbles := by
  intro a b h
  have : a.data.toList = b.data.toList := by
    have := congrArg packList h
    simpa only [bytesToNibbles, packList_flatMap] using this
  cases a; cases b
  simp only [ByteArray.mk.injEq]
  exact Array.toList_inj.1 this

theorem nibblesOf_split (hi lo : UInt8) (h1 : hi < 16) (h2 : lo < 16) :
    nibblesOf ((hi <<< 4) ||| lo) = [hi, lo] := by
  have : ((hi <<< 4 ||| lo) >>> 4) = hi ∧ ((hi <<< 4 ||| lo) &&& 0x0f) = lo := by bv_decide
  simp [nibblesOf, this.1, this.2]

theorem flatMap_packList : ∀ (k : List UInt8), k.length % 2 = 0 → (∀ x ∈ k, x < 16) →
    (packList k).flatMap nibblesOf = k
  | [], _, _ => rfl
  | [x], h, _ => by simp at h
  | hi :: lo :: t, h, hx => by
    simp only [packList, List.flatMap_cons]
    rw [nibblesOf_split hi lo (hx hi (by simp)) (hx lo (by simp)),
      flatMap_packList t (by simp at h; omega) (fun x hm => hx x (by simp [hm]))]
    rfl

theorem bytesToNibbles_packNibbles (k : List UInt8) (h : k.length % 2 = 0)
    (hx : ∀ x ∈ k, x < 16) : bytesToNibbles (packNibbles k) = k := by
  simp only [bytesToNibbles, packNibbles, List.toList_toArray]
  exact flatMap_packList k h hx

/-- `Trie.rootBytes` does not depend on the order of distinct keys. -/
theorem rootBytes_perm {l l' : List (Bytes × Bytes)} (hp : l.Perm l') (hnd : (l.map (·.1)).Nodup) :
    Evm.Trie.rootBytes l = Evm.Trie.rootBytes l' := by
  unfold Evm.Trie.rootBytes
  have he : l.isEmpty = l'.isEmpty := by
    cases l <;> cases l' <;> simp_all [List.Perm.eq_nil]
  rw [he]
  split
  · rfl
  · simp only []
    rw [patricialise_perm _ _ (hp.map _)]
    have : ((l.map fun x => match x with | (k, v) => (bytesToNibbles k, v)).map (·.1)) =
        (l.map (·.1)).map bytesToNibbles := by
      simp only [List.map_map]; apply List.map_congr_left; intro x _; rfl
    rw [this]
    exact List.Pairwise.map bytesToNibbles (fun _ _ h e => h (bytesToNibbles_injective e)) hnd

/-! ## L1 corollaries: the checker's root and its parallel split -/

theorem hi_lt (x : UInt8) : x >>> 4 < 16 := by bv_decide
theorem lo_lt (x : UInt8) : x &&& 0x0f < 16 := by bv_decide

theorem nibblesOf_lt (x : UInt8) : ∀ y ∈ nibblesOf x, y < 16 := by
  intro y hy
  simp only [nibblesOf, List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl
  · exact hi_lt x
  · exact lo_lt x

theorem length_flatMap_nibblesOf : ∀ xs : List UInt8, (xs.flatMap nibblesOf).length = 2 * xs.length
  | [] => rfl
  | x :: xs => by
    rw [List.flatMap_cons, List.length_append, length_flatMap_nibblesOf xs]
    simp only [nibblesOf, List.length_cons, List.length_nil]; omega

theorem length_bytesToNibbles (b : Bytes) : (bytesToNibbles b).length = 2 * b.size := by
  rw [bytesToNibbles, length_flatMap_nibblesOf, Array.length_toList]; rfl

theorem nibblesOf_lex (x y : UInt8) (h : x < y) :
    x >>> 4 < y >>> 4 ∨ (x >>> 4 = y >>> 4 ∧ x &&& 0x0f < y &&& 0x0f) := by
  bv_decide

/-- Splitting bytes into nibbles keeps the lexicographic order. -/
theorem flatMap_nibblesOf_lt {xs ys : List UInt8} (h : xs < ys) :
    xs.flatMap nibblesOf < ys.flatMap nibblesOf := by
  induction h with
  | nil => simp [nibblesOf]
  | rel h =>
    simp only [List.flatMap_cons, nibblesOf, List.cons_append, List.nil_append]
    rcases nibblesOf_lex _ _ h with h1 | ⟨h1, h2⟩
    · exact List.Lex.rel h1
    · rw [h1]; exact List.Lex.cons (List.Lex.rel h2)
  | cons _ ih =>
    simp only [List.flatMap_cons, nibblesOf, List.cons_append, List.nil_append]
    exact List.Lex.cons (List.Lex.cons ih)

/-- The checker's root equals the spec's, for 32-byte keys in ascending order. -/
theorem rootBytes_eq (items : List (Bytes × Bytes))
    (hlen : ∀ kv ∈ items, kv.1.size = 32)
    (hsorted : items.Pairwise (fun a b => a.1.data.toList < b.1.data.toList)) :
    Stack.rootBytes items = Evm.Trie.rootBytes items := by
  have hm : (items.map fun kv => (bytesToNibbles kv.1, kv.2)) =
      items.map fun x => match x with | (k, v) => (bytesToNibbles k, v) :=
    List.map_congr_left fun _ _ => rfl
  unfold Stack.rootBytes Evm.Trie.rootBytes
  by_cases he : items = []
  · subst he; rfl
  · have h1 : ∀ kw ∈ items.map (fun kv => (bytesToNibbles kv.1, kv.2)), kw.1.length = 64 := by
      intro kw hkw
      obtain ⟨kx, hkx, rfl⟩ := List.mem_map.1 hkw
      simp [length_bytesToNibbles, hlen kx hkx]
    have h2 : (items.map (fun kv => (bytesToNibbles kv.1, kv.2))).Pairwise
        (fun a b => a.1 < b.1) := by
      rw [List.pairwise_map]
      exact hsorted.imp fun h => flatMap_nibblesOf_lt h
    have h3 : ∀ kw ∈ items.map (fun kv => (bytesToNibbles kv.1, kv.2)), ∀ x ∈ kw.1, x < 16 := by
      intro kw hkw x hx
      obtain ⟨kx, -, rfl⟩ := List.mem_map.1 hkw
      obtain ⟨b, -, hb⟩ := List.mem_flatMap.1 hx
      exact nibblesOf_lt b x hb
    rw [build_eq_patricialise _ 64 ⟨h1, h2, by simp⟩ h3 (by simpa using he), hm]
    have : items.isEmpty = false := by cases items <;> simp_all
    simp [this]

/-- Over keys of positive length, the keys whose first nibble is `x`, stripped, are the
    leaves under `[x]`. -/
theorem filter_nib_eq_prefixed (x : UInt8) : ∀ (items : Items), (∀ kv ∈ items, kv.1 ≠ []) →
    (items.filter fun kv => nib kv.1 0 = x).map (fun kv => (kv.1.drop 1, kv.2)) =
      prefixed [x] items
  | [], _ => rfl
  | (k, v) :: rest, h => by
    have ih := filter_nib_eq_prefixed x rest fun kv hm => h kv (List.mem_cons_of_mem _ hm)
    obtain ⟨y, t, rfl⟩ : ∃ y t, k = y :: t := by
      cases k with
      | nil => exact absurd rfl (h _ List.mem_cons_self)
      | cons y t => exact ⟨y, t, rfl⟩
    unfold prefixed at ih ⊢
    have e1 : decide (nib (y :: t) 0 = x) = decide (y = x) := rfl
    have e2 : [x].isPrefixOf (y :: t) = decide (y = x) := by
      by_cases hy : y = x
      · subst hy; simp [List.isPrefixOf]
      · simp [List.isPrefixOf, hy, Ne.symm hy]
    rw [List.filter_cons, List.filterMap_cons, e1, e2]
    by_cases hy : y = x
    · simp only [hy, decide_true, ↓reduceIte, List.map_cons, ih]; rfl
    · simp only [hy, decide_false, Bool.false_eq_true, ↓reduceIte, ih]

/-- **The parallel path.** With two or more distinct first nibbles the root is a branch
    whose child `i` is the subtrie, built at depth 1, of the keys starting with `i`. -/
theorem build_split (items : Items) (n : Nat) (h : SortedKeys 0 n items)
    (hnib : ∀ kv ∈ items, ∀ x ∈ kv.1, x < 16)
    (hsplit : ∃ a ∈ items, ∃ b ∈ items, nib a.1 0 ≠ nib b.1 0) :
    build 0 items =
      some (.list ((List.range 16).map (fun i =>
        match build 1 (items.filter fun kv => nib kv.1 0 = UInt8.ofNat i) with
        | none      => emptyItem
        | some node => nodeRef node) ++ [emptyItem])) := by
  obtain ⟨a, ha, b, hb, hab⟩ := hsplit
  have hpos : ∀ kv ∈ items, kv.1 ≠ [] := by
    intro kv hkv e
    have h0 : n = 0 := by rw [← h.1 kv hkv, e]; rfl
    apply hab
    rw [List.eq_nil_of_length_eq_zero ((h.1 a ha).trans h0),
      List.eq_nil_of_length_eq_zero ((h.1 b hb).trans h0)]
  have hterm : terminal items = Bytes.empty := by
    have : items.filter (·.1.isEmpty) = [] := by
      rw [List.filter_eq_nil_iff]
      intro kv hkv; simpa [List.isEmpty_iff] using hpos kv hkv
    simp [terminal, this]
  rw [build_eq_patricialise items n h hnib (List.ne_nil_of_mem ha),
    patricialise_ge2 _ (two_le_length ha hb (by rintro rfl; exact hab rfl)),
    lcp_eq_nil (List.mem_map_of_mem ha) (List.mem_map_of_mem hb) hab]
  simp only [List.length_nil, gt_iff_lt, Nat.lt_irrefl, ite_false, hterm]
  congr 4
  funext i
  have hf := filter_nib_eq_prefixed (UInt8.ofNat i) items hpos
  by_cases he : prefixed [UInt8.ofNat i] items = []
  · have : items.filter (fun kv => nib kv.1 0 = UInt8.ofNat i) = [] := by
      rw [he] at hf; exact List.eq_nil_of_map_eq_nil hf
    simp only [he, ↓reduceIte, this]
    rfl
  · have hne : items.filter (fun kv => nib kv.1 0 = UInt8.ofNat i) ≠ [] := by
      intro e; rw [e] at hf; exact he hf.symm
    have hs : SortedKeys 1 n (items.filter fun kv => nib kv.1 0 = UInt8.ofNat i) := by
      refine ⟨fun kv hkv => h.1 kv (List.mem_filter.1 hkv).1,
        h.2.1.sublist List.filter_sublist, ?_⟩
      intro x hx y hy
      have hx' := List.mem_filter.1 hx
      have hy' := List.mem_filter.1 hy
      have tk : ∀ k : List UInt8, k ≠ [] → k.take 1 = [nib k 0] := by
        intro k hk; cases k with
        | nil => exact absurd rfl hk
        | cons z t => simp [nib]
      rw [tk _ (hpos _ hx'.1), tk _ (hpos _ hy'.1)]
      simp only [decide_eq_true_eq] at hx' hy'
      rw [hx'.2, hy'.2]
    rw [build_eq_patricialise_at 1 n _ hs (fun kv hkv => hnib kv (List.mem_filter.1 hkv).1) hne, hf]
    simp only [he, ↓reduceIte]

/-! ## L4 — two levels -/

section TwoLevels
open Evm.Frontier (State Account accountRlp emptyCodeHashBytes)

/-- An account's storage leaves: hashed slot, RLP of the value (`Frontier.storageRootBytes`'s
    items). -/
def storageItems (σ : State) (a : Address) : List (Bytes × Bytes) :=
  σ.storage.filterMap fun ((b, slot), v) =>
    if b = a then
      some (Evm.Crypto.keccak256Bytes (U256.toBytesBE slot), Rlp.encode (.bytes (Rlp.natToBytes v.toNat)))
    else none

/-- An account's code hash, as `Frontier.stateRootBytes` computes it. -/
def codeHashOf (acc : Account) : Bytes :=
  if acc.code.size = 0 then emptyCodeHashBytes else Evm.Crypto.keccak256Bytes acc.code

/-- The grouping pass of `Frontier.stateRootBytes`: an address's group holds its storage
    leaves, newest first. -/
theorem storageByAddr_getD (a : Address) : ∀ (st : List ((Address × U256) × U256))
    (m : Std.HashMap Nat (List (Bytes × Bytes))),
    (st.foldl (fun m ((b, slot), v) =>
        let item := ( Evm.Crypto.keccak256Bytes (Evm.U256.toBytesBE slot)
                    , Evm.Rlp.encode (.bytes (Evm.Rlp.natToBytes v.toNat)) )
        m.insert b.toNat (item :: m.getD b.toNat [])) m).getD a.toNat [] =
      (st.filterMap fun ((b, slot), v) =>
        if b = a then
          some (Evm.Crypto.keccak256Bytes (U256.toBytesBE slot),
            Rlp.encode (.bytes (Rlp.natToBytes v.toNat)))
        else none).reverse ++ m.getD a.toNat []
  | [], m => by simp
  | ((b, slot), v) :: st, m => by
    simp only [List.foldl_cons, List.filterMap_cons]
    rw [storageByAddr_getD a st, Std.HashMap.getD_insert]
    by_cases hb : b = a
    · subst hb; simp
    · have : b.toNat ≠ a.toNat := fun e => hb (BitVec.eq_of_toNat_eq e)
      simp [hb, this]

/-- **L4.** The world-state root is the account trie over leaves that carry their storage
    tries' roots, the leaves of both levels in any order (the worker's hashed order) as long as
    their hashed keys are distinct (`rootBytes_perm`). -/
theorem stateRoot_two_levels (σ : State) (slots : Address → List (Bytes × Bytes))
    (accts : List (Bytes × Bytes))
    (hslots : ∀ a, (slots a).Perm (storageItems σ a))
    (hslotKeys : ∀ a, ((storageItems σ a).map (·.1)).Nodup)
    (haccts : accts.Perm (σ.accounts.map fun aa =>
      (Evm.Crypto.keccak256Bytes (Address.toBytesBE aa.1),
       accountRlp (Evm.Trie.rootBytes (slots aa.1)) (codeHashOf aa.2) aa.2)))
    (hacctKeys : (accts.map (·.1)).Nodup) :
    Evm.Frontier.stateRootBytes σ = Evm.Trie.rootBytes accts := by
  unfold Evm.Frontier.stateRootBytes
  simp only [storageByAddr_getD, Std.HashMap.getD_empty, List.append_nil, List.reverse_reverse]
  rw [rootBytes_perm haccts hacctKeys]
  congr 1
  apply List.map_congr_left
  intro aa _
  rw [← rootBytes_perm (hslots aa.1).symm (hslotKeys aa.1)]
  rfl

end TwoLevels

/-! ## P2 — the step from the layers' keys

The anchors' incremental check (`eita check-root --from`, root.lisp `incremental-root`) does
not see a block's writes: it sees the keys of the layers above a verified anchor, and the
post-state's leaves. `Persist.Layered.applyAll_untouched_acct`/`_slot`: a key no such layer
holds reads as at the anchor. So its step is `stepFrontier F post D` with `D` those keys (their
values unused), and what it rests on is that the leaves agree outside them (`AgreeOutside`),
not that the post-state is `update pre D` (an unsorted list): F2 and `Trie1.root_step` again,
up to the order of distinct keys (`patricialise_perm`). -/

/-- The leaves `pre` and `post` agree outside the keys `D` names: the dirty set is sound. -/
def AgreeOutside (D : Writes) (pre post : Items) : Prop :=
  ∀ kv : List UInt8 × Bytes, written D kv.1 = false → (kv ∈ pre ↔ kv ∈ post)

theorem nodup_of_keys {l : Items} (h : (l.map (·.1)).Nodup) : l.Nodup :=
  List.Pairwise.of_map (·.1) (fun _ _ h e => h (by rw [e])) h

/-- A clean prefix has the same leaves, up to order. -/
theorem prefixed_perm_agree {p : List UInt8} {D : Writes} {pre post : Items}
    (hpre : (pre.map (·.1)).Nodup) (hpost : (post.map (·.1)).Nodup)
    (hag : AgreeOutside D pre post) (hclean : dirty D p = false) :
    (prefixed p pre).Perm (prefixed p post) := by
  have hw : ∀ k : List UInt8, p <+: k → written D k = false := by
    intro k hk
    simp only [dirty, List.any_eq_false] at hclean
    simp only [written, List.any_eq_false, beq_iff_eq]
    intro w hwD hwk
    exact hclean w hwD (by rw [hwk]; simpa using hk)
  refine (List.perm_ext_iff_of_nodup (nodup_of_keys (nodup_prefixed hpre)) (nodup_of_keys (nodup_prefixed hpost))).2 ?_
  intro y
  constructor
  · intro hy
    obtain ⟨kv, hkv, hp, rfl⟩ := of_mem_prefixed hy
    exact mem_prefixed ((hag kv (hw _ hp)).1 hkv) hp
  · intro hy
    obtain ⟨kv, hkv, hp, rfl⟩ := of_mem_prefixed hy
    exact mem_prefixed ((hag kv (hw _ hp)).2 hkv) hp

/-- **F1 from the layers.** A clean prefix keeps its reference. -/
theorem subRef_agree {p : List UInt8} {D : Writes} {pre post : Items}
    (hpre : (pre.map (·.1)).Nodup) (hpost : (post.map (·.1)).Nodup)
    (hag : AgreeOutside D pre post) (hclean : dirty D p = false) :
    subRef p pre = subRef p post := by
  have hperm := prefixed_perm_agree hpre hpost hag hclean
  unfold subRef
  by_cases h : prefixed p pre = []
  · rw [h] at hperm; rw [h, hperm.nil_eq.symm]
  · have h' : prefixed p post ≠ [] := fun e => h (by rw [e] at hperm; exact hperm.eq_nil)
    simp only [h, h', ↓reduceIte]; rw [patricialise_perm _ _ hperm (nodup_prefixed hpre)]

/-- **F2 from the layers.** -/
theorem frontierOK_step_agree {d : Nat} {F : List UInt8 → Rlp.Item} {D : Writes} {pre post : Items}
    (hF : FrontierOK d F pre) (hpre : (pre.map (·.1)).Nodup) (hpost : (post.map (·.1)).Nodup)
    (hag : AgreeOutside D pre post) : FrontierOK d (stepFrontier F post D) post := by
  intro p hp
  unfold stepFrontier
  cases hd : dirty D p
  · simp only [Bool.false_eq_true, ite_false]; rw [hF p hp, subRef_agree hpre hpost hag hd]
  · rfl

/-- An untouched trie keeps its root (the check reads it from `roots.dat`). -/
theorem rootN_agree {pre post : Items} (hpre : (pre.map (·.1)).Nodup) (hpost : (post.map (·.1)).Nodup)
    (hag : AgreeOutside [] pre post) : rootN pre = rootN post := by
  have hperm : pre.Perm post :=
    (List.perm_ext_iff_of_nodup (nodup_of_keys hpre) (nodup_of_keys hpost)).2 fun kv => hag kv (by simp [written])
  unfold rootN
  rw [patricialise_perm _ _ hperm hpre]
  by_cases h : pre = []
  · rw [h] at hperm; rw [h, hperm.nil_eq.symm]
  · have h' : post ≠ [] := fun e => h (by rw [e] at hperm; exact hperm.eq_nil)
    simp [List.isEmpty_iff, h, h']

/-- **One trie's incremental root from the layers' keys** is the root of its post-state. -/
theorem Trie1.root_step_agree (hk : Keccak32) (t : Trie1) (n : Nat) (pre post : Items) (D : Writes)
    (hF : FrontierOK t.d t.F pre) (hpre : (pre.map (·.1)).Nodup) (hwf : WellFormed n post)
    (hdn : t.d ≤ n) (hag : AgreeOutside D pre post) :
    (t.step post D).root post = rootN post := by
  unfold Trie1.root Trie1.step
  simp only
  split
  · rename_i h
    obtain ⟨hd0, hne, hdense⟩ := h
    rw [assemble_congr (F := fun p => subRef p post) (Nat.pos_of_ne_zero hd0)
        (frontierOK_step_agree hF hpre hwf.2 hag),
      ← patricialise_assemble hk t.d n _ hwf (Nat.pos_of_ne_zero hd0) hdn hne hdense]
    cases post with
    | nil => exact absurd rfl hne
    | cons _ _ => rfl
  · rfl

/-- A trie rebuilt whole (no region, a WIPED contract, or not dense), and given a frontier at
    depth `d` (the stack build's capture, L1′). -/
def Trie1.rebuild (d : Nat) (post : Items) : Trie1 := ⟨d, fun p => subRef p post⟩

theorem Trie1.root_rebuild (hk : Keccak32) (d n : Nat) (post : Items) (hwf : WellFormed n post)
    (hdn : d ≤ n) : (Trie1.rebuild d post).root post = rootN post := by
  unfold Trie1.root Trie1.rebuild
  simp only
  split
  · rename_i h
    obtain ⟨hd0, hne, hdense⟩ := h
    rw [← patricialise_assemble hk d n _ hwf (Nat.pos_of_ne_zero hd0) hdn hne hdense]
    cases post with
    | nil => exact absurd rfl hne
    | cons _ _ => rfl
  · rfl

/-! ## R — the worker's two levels over the layered store (the refinement gap) -/

/-- The root worker's state (`docs/state-snapshot-format.md`, "The frontier"): the account
    trie and every contract's storage trie, by hashed address, and the storage roots
    (`roots.dat`; `emptyRootBytes` for an account without storage). -/
structure Worker where
  acct  : Trie1
  sto   : List UInt8 → Trie1
  roots : List UInt8 → Bytes

/-- The leaves of both levels at a block, as the layered store composes them (each range a
    `Persist.Layered.viewRange`, F3): per hashed address its storage leaves, and the account
    leaves given every account's storage root. -/
structure Leaves where
  slots : List UInt8 → Items
  accts : (List UInt8 → Bytes) → Items

/-- The worker is right at a block: every frontier is its trie's, every root its storage
    trie's. -/
def Worker.OK (W : Worker) (L : Leaves) : Prop :=
  FrontierOK W.acct.d W.acct.F (L.accts W.roots) ∧
  ∀ c, FrontierOK (W.sto c).d (W.sto c).F (L.slots c) ∧ W.roots c = rootN (L.slots c)

/-- One check from a verified anchor (or one block): per contract, its storage trie stepped
    over the layers' keys `stoKeys c`, or rebuilt whole at depth `d` (`whole c = some d`: no
    region, WIPED, or not dense); an untouched contract keeps its root (`roots.dat`); then the
    account trie stepped over `acctKeys` (the layers' accounts, which hold every contract they
    touch). The worker's state after it and its root. -/
def Worker.step (W : Worker) (L' : Leaves) (stoKeys : List UInt8 → Writes)
    (whole : List UInt8 → Option Nat) (acctKeys : Writes) : Worker × Bytes :=
  let sto := fun c => match whole c with
    | some d => Trie1.rebuild d (L'.slots c)
    | none => (W.sto c).step (L'.slots c) (stoKeys c)
  let roots := fun c => if (stoKeys c).isEmpty && (whole c).isNone then W.roots c else (sto c).root (L'.slots c)
  let acct := W.acct.step (L'.accts roots) acctKeys
  (⟨acct, sto, roots⟩, acct.root (L'.accts roots))

/-- A nibble-keyed leaf as a byte-keyed one. -/
def unpack (kv : List UInt8 × Bytes) : Bytes × Bytes := (packNibbles kv.1, kv.2)

/-- An address's key in the account trie, as nibbles. -/
def hkey (a : Address) : List UInt8 := bytesToNibbles (Evm.Crypto.keccak256Bytes (Address.toBytesBE a))

theorem nodup_unpack {n : Nat} {l : Items} (hwf : WellFormed n l) (hn : n % 2 = 0) :
    ((l.map unpack).map (·.1)).Nodup := by
  have h := hwf.2
  simp only [List.Nodup, List.map_map, List.pairwise_map] at h ⊢
  refine h.imp_of_mem fun ha hb hne e => hne ?_
  have := congrArg bytesToNibbles e
  simp only [Function.comp, unpack] at this
  rwa [bytesToNibbles_packNibbles _ (by rw [(hwf.1 _ ha).1]; exact hn) (hwf.1 _ ha).2,
    bytesToNibbles_packNibbles _ (by rw [(hwf.1 _ hb).1]; exact hn) (hwf.1 _ hb).2] at this

/-- Over well-formed even-length nibble keys, `rootN` is `Trie.rootBytes` of the packed keys. -/
theorem rootN_eq_rootBytes {n : Nat} (items : Items) (hwf : WellFormed n items) (hn : n % 2 = 0) :
    rootN items = Evm.Trie.rootBytes (items.map unpack) := by
  have e : ((items.map unpack).map fun x => match x with | (k, v) => (bytesToNibbles k, v)) =
      items := by
    rw [List.map_map]
    conv => rhs; rw [← List.map_id items]
    apply List.map_congr_left
    intro kv hkv
    simp only [Function.comp, unpack, id]
    rw [bytesToNibbles_packNibbles _ (by rw [(hwf.1 kv hkv).1]; exact hn) (hwf.1 kv hkv).2]
  unfold rootN Evm.Trie.rootBytes
  simp only [List.isEmpty_map]
  rw [e]

/-- **R, the refinement gap.** From a right worker state at the anchor, a check whose leaves
    `L'` are the layered store's composition at the stack's top, the dirty sets sound
    (`AgreeOutside`: `Persist.Layered.applyAll_untouched_acct`/`_slot` over the layers above
    the anchor; a contract the layers WIPED is rebuilt whole, `whole c`), leaves the worker
    right, and its root is the fork's `stateRootBytes` of the composed state `σ'` (whose leaves
    `L'` holds in hashed order). It assembles F2 (`frontierOK_step_agree`), L2 (through
    `Trie1.root_step_agree`, `Trie1.root_rebuild`) and L4 (`stateRoot_two_levels`); F3
    (`Persist.Layered.viewRange_slot`, `viewRange_acct`) is what makes `L'` the store's
    composition. root.lisp's `incremental-root` mirrors `Worker.step`; until it is extracted,
    the header root at every anchor is the check. -/
theorem layered_frontier_root_eq (hk : Keccak32) (W : Worker) (L L' : Leaves)
    (stoKeys : List UInt8 → Writes) (whole : List UInt8 → Option Nat) (acctKeys : Writes)
    (σ' : Evm.Frontier.State)
    (hW : W.OK L)
    (hsto : ∀ c, (whole c = none → AgreeOutside (stoKeys c) (L.slots c) (L'.slots c)) ∧
      ((L.slots c).map (·.1)).Nodup ∧ WellFormed 64 (L'.slots c) ∧ (W.sto c).d ≤ 64 ∧
      ∀ d, whole c = some d → d ≤ 64)
    (hacct : AgreeOutside acctKeys (L.accts W.roots) (L'.accts fun c => rootN (L'.slots c)))
    (hacctPre : ((L.accts W.roots).map (·.1)).Nodup)
    (hacctWf : WellFormed 64 (L'.accts fun c => rootN (L'.slots c))) (hdn : W.acct.d ≤ 64)
    (hσsto : ∀ a, ((L'.slots (hkey a)).map unpack).Perm (storageItems σ' a))
    (hσacct : ((L'.accts fun c => rootN (L'.slots c)).map unpack).Perm
      (σ'.accounts.map fun aa => (Evm.Crypto.keccak256Bytes (Address.toBytesBE aa.1),
        Evm.Frontier.accountRlp (rootN (L'.slots (hkey aa.1))) (codeHashOf aa.2) aa.2))) :
    (W.step L' stoKeys whole acctKeys).1.OK L' ∧
    (W.step L' stoKeys whole acctKeys).2 = Evm.Frontier.stateRootBytes σ' := by
  have hstoOK : ∀ c, FrontierOK ((match whole c with
      | some d => Trie1.rebuild d (L'.slots c)
      | none => (W.sto c).step (L'.slots c) (stoKeys c)).d)
      (match whole c with
      | some d => Trie1.rebuild d (L'.slots c)
      | none => (W.sto c).step (L'.slots c) (stoKeys c)).F (L'.slots c) ∧
      (match whole c with
      | some d => Trie1.rebuild d (L'.slots c)
      | none => (W.sto c).step (L'.slots c) (stoKeys c)).root (L'.slots c) = rootN (L'.slots c) := by
    intro c
    obtain ⟨hag, hpre, hwf, hd, hwd⟩ := hsto c
    cases hw : whole c with
    | some d => exact ⟨fun _ _ => rfl, Trie1.root_rebuild hk d 64 _ hwf (hwd d hw)⟩
    | none =>
      exact ⟨frontierOK_step_agree (hW.2 c).1 hpre hwf.2 (hag hw),
        Trie1.root_step_agree hk (W.sto c) 64 _ _ _ (hW.2 c).1 hpre hwf hd (hag hw)⟩
  have hroots : ∀ c, (if (stoKeys c).isEmpty && (whole c).isNone then W.roots c else
      (match whole c with
      | some d => Trie1.rebuild d (L'.slots c)
      | none => (W.sto c).step (L'.slots c) (stoKeys c)).root (L'.slots c)) = rootN (L'.slots c) := by
    intro c
    split
    · rename_i h
      simp only [Bool.and_eq_true, List.isEmpty_iff, Option.isNone_iff_eq_none] at h
      obtain ⟨hag, hpre, hwf, _, _⟩ := hsto c
      rw [(hW.2 c).2]
      have := hag h.2
      rw [h.1] at this
      exact rootN_agree hpre hwf.2 this
    · exact (hstoOK c).2
  unfold Worker.step
  simp only [funext hroots]
  refine ⟨⟨?_, fun c => ⟨(hstoOK c).1, rfl⟩⟩, ?_⟩
  · exact frontierOK_step_agree hW.1 hacctPre hacctWf.2 hacct
  · rw [Trie1.root_step_agree hk W.acct 64 _ _ acctKeys hW.1 hacctPre hacctWf hdn hacct,
      rootN_eq_rootBytes _ hacctWf (by decide)]
    have hslot : ∀ a, Evm.Trie.rootBytes ((L'.slots (hkey a)).map unpack) =
        rootN (L'.slots (hkey a)) := fun a =>
      (rootN_eq_rootBytes _ (hsto (hkey a)).2.2.1 (by decide)).symm
    refine (stateRoot_two_levels σ' (fun a => (L'.slots (hkey a)).map unpack) _ hσsto
      (fun a => ((hσsto a).map Prod.fst).nodup_iff.1 (nodup_unpack (hsto (hkey a)).2.2.1 (by decide)))
      ?_ (nodup_unpack hacctWf (by decide))).symm
    simp only [hslot]
    exact hσacct

end Evm.Trie.Frontier

/-
  Evm.Frontier.Vm.Runtime — code-level helpers (jumpdest analysis).

  EELS reference: ethereum/frontier/vm/runtime.py (`get_valid_jump_destinations`). Walks the
  code linearly, treating PUSH1..PUSH32 immediates as data so that 0x5b bytes inside them do not
  register as JUMPDESTs.

  The walk is one total function, `jumpDestFlags`, structurally recursive on the code's bytes, so
  the kernel can evaluate it and proofs can step through a taken JUMP/JUMPI. `isJumpDest_iff`
  states what it computes without reference to the walk: a position is a valid destination iff
  it is an instruction boundary (`Boundary`: reached from 0 by instruction widths) holding 0x5b.
-/

import Evm.BaseTypes

namespace Evm.Frontier.Vm.Runtime

/-- The bytes an instruction occupies: 1 + n for PUSHn (0x60..0x7f), else 1. -/
def width (op : UInt8) : Nat := if 0x60 ≤ op ∧ op ≤ 0x7f then op.toNat - 0x5e else 1

/-- One flag per byte of `l`: `true` at an opcode (not PUSH data) satisfying `p`. `skip`
    counts the PUSH-immediate bytes still to pass before the next opcode. -/
def opFlags (p : UInt8 → Bool) : List UInt8 → Nat → List Bool
  | [], _ => []
  | _ :: bs, skip + 1 => false :: opFlags p bs skip
  | b :: bs, 0 => p b :: opFlags p bs (width b - 1)

/-- The JUMPDEST flags of a code. -/
abbrev jumpDestFlags (l : List UInt8) (s : Nat) : List Bool := opFlags (· == 0x5b) l s

/-- Is `pos` a valid jump destination of `code` (EELS `valid_jump_destinations`)? -/
def isJumpDest (code : Evm.Bytes) (pos : Nat) : Bool :=
  (jumpDestFlags code.data.toList 0).getD pos false

/-- The same flags as a bitmap (byte `i` is `1` iff `isJumpDest code i`, see
    `bitmapHas_jumpDestBitmap`), built once per frame by `Evm.fresh`. -/
def jumpDestBitmap (code : Evm.Bytes) : Evm.Bytes :=
  ⟨((jumpDestFlags code.data.toList 0).map fun f => if f then (1 : UInt8) else 0).toArray⟩

/-- O(1) bitmap query. -/
def bitmapHas (bm : Evm.Bytes) (pos : Nat) : Bool :=
  pos < bm.size ∧ bm.get! pos = (1 : UInt8)

/-! ## What the walk computes -/

/-- `Boundary l s p`: `p` is an instruction boundary of `l` when the walk's next instruction
    starts at `s` (the code's boundaries are `Boundary code 0`). -/
inductive Boundary (l : List UInt8) : Nat → Nat → Prop
  | here (s : Nat) : Boundary l s s
  | step {s p : Nat} (h : s < l.length) : Boundary l (s + width l[s]) p → Boundary l s p

theorem width_pos (op : UInt8) : 1 ≤ width op := by
  unfold width; split
  · rename_i h
    have : (0x60 : UInt8).toNat ≤ op.toNat := h.1
    simp at this; omega
  · exact Nat.le_refl _

theorem Boundary.le {l : List UInt8} {s p : Nat} (h : Boundary l s p) : s ≤ p := by
  induction h with
  | here => exact Nat.le_refl _
  | @step s p hlt _ ih => have := width_pos l[s]; omega

theorem boundary_cons_succ (b : UInt8) (bs : List UInt8) (s p : Nat) :
    Boundary (b :: bs) (s + 1) (p + 1) ↔ Boundary bs s p := by
  constructor
  · intro h
    generalize hs : s + 1 = s' at h
    generalize hp : p + 1 = p' at h
    induction h generalizing s with
    | here => subst hs; cases hp; exact .here _
    | step hlt _ ih =>
      subst hs
      have hlt' : s < bs.length := by simp at hlt; omega
      refine .step hlt' ?_
      exact ih (s + width bs[s]) (by simp; omega) hp
  · intro h
    induction h with
    | here => exact .here _
    | step hlt _ ih =>
      refine .step (by simp; omega) ?_
      simpa [Nat.add_right_comm] using ih

theorem boundary_cons_zero (b : UInt8) (bs : List UInt8) (p : Nat) :
    Boundary (b :: bs) 0 (p + 1) ↔ Boundary bs (width b - 1) p := by
  have hw := width_pos b
  rw [← boundary_cons_succ b bs, Nat.sub_add_cancel hw]
  constructor
  · intro h; cases h with
    | step _ h => simpa using h
  · intro h; exact .step (by simp) (by simpa using h)

theorem boundary_succ_zero (b : UInt8) (bs : List UInt8) (s : Nat) :
    ¬ Boundary (b :: bs) (s + 1) 0 := fun h => by have := h.le; omega

theorem getD_opFlags (p : UInt8 → Bool) (l : List UInt8) (s i : Nat) :
    ((opFlags p l s)[i]?).getD false = true ↔
      Boundary l s i ∧ ∃ h : i < l.length, p l[i] = true := by
  induction l generalizing s i with
  | nil => simp [opFlags]
  | cons b bs ih =>
    cases s with
    | succ s =>
      cases i with
      | zero => simp [opFlags, boundary_succ_zero]
      | succ i => simp [opFlags, ih, boundary_cons_succ]
    | zero =>
      cases i with
      | zero => simp [opFlags, Boundary.here]
      | succ i => simp [opFlags, ih, boundary_cons_zero]

/-- The flags depend only on the bytes at instruction boundaries: PUSH data is never read. -/
theorem opFlags_congr (p : UInt8 → Bool) {l l' : List UInt8} {s : Nat} (hlen : l.length = l'.length)
    (h : ∀ i (hi : i < l.length) (hi' : i < l'.length), Boundary l s i → l[i] = l'[i]) :
    opFlags p l s = opFlags p l' s := by
  induction l generalizing l' s with
  | nil => cases l' with
    | nil => rfl
    | cons => simp at hlen
  | cons b bs ih => cases l' with
    | nil => simp at hlen
    | cons b' bs' =>
      have hl : bs.length = bs'.length := by simpa using hlen
      cases s with
      | succ s =>
        simp only [opFlags]
        refine congrArg _ (ih hl fun i hi hi' hb => ?_)
        have := h (i + 1) (by simp; omega) (by simp; omega) ((boundary_cons_succ b bs s i).2 hb)
        simpa using this
      | zero =>
        have hb : b = b' := h 0 (by simp) (by simp) (.here 0)
        subst hb
        simp only [opFlags]
        refine congrArg _ (ih hl fun i hi hi' hbd => ?_)
        have := h (i + 1) (by simp; omega) (by simp; omega) ((boundary_cons_zero b bs i).2 hbd)
        simpa using this

/-- **The characterization**: `pos` is a valid jump destination iff it is an instruction
    boundary of the code (not inside PUSH data) and the byte there is JUMPDEST (0x5b). -/
theorem isJumpDest_iff (code : Evm.Bytes) (pos : Nat) :
    isJumpDest code pos = true ↔
      Boundary code.data.toList 0 pos ∧ ∃ h : pos < code.size, code[pos] = 0x5b := by
  rw [isJumpDest, List.getD_eq_getElem?_getD, jumpDestFlags, getD_opFlags]
  simp only [Array.length_toList, ByteArray.size]
  constructor
  · rintro ⟨hb, h, hx⟩; exact ⟨hb, h, by simpa [ByteArray.getElem_eq_getElem_data] using hx⟩
  · rintro ⟨hb, h, hx⟩; exact ⟨hb, h, by simpa [ByteArray.getElem_eq_getElem_data] using hx⟩

/-- The bitmap answers exactly as the walk. -/
theorem bitmapHas_jumpDestBitmap (code : Evm.Bytes) (pos : Nat) :
    bitmapHas (jumpDestBitmap code) pos = isJumpDest code pos := by
  simp only [bitmapHas, jumpDestBitmap, isJumpDest, ByteArray.size, List.size_toArray,
    List.length_map]
  rw [List.getD_eq_getElem?_getD]
  by_cases h : pos < (jumpDestFlags code.data.toList 0).length
  · rw [List.getElem?_eq_getElem h]
    simp only [h, Option.getD_some, ByteArray.get!]
    rw [getElem!_pos _ _ (by simpa using h)]
    simp only [List.getElem_toArray, List.getElem_map]
    split <;> simp_all
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt h)]
    simp [h]

end Evm.Frontier.Vm.Runtime

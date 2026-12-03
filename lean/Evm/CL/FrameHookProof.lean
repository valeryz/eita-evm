import Evm.CL.EffectCallProof
import Evm.CL.EffectSload
import Evm.Arc.Spec.NativeCoin

/-! # CL/FrameHookProof — a chain's frame-init hook runs in the caller's scope

A chain may hook the start of a value-bearing frame (`Ctx.frameInit`, Arc: arc-node
`before_frame_init`, whose unmetered blocklist reads warm two storage slots). The hook runs
before the child's save point, so what it does belongs to the CALLER: the child's rollback
cannot undo it. Placing it after the save point was the Arc bug at block 34,446,946: a
reverted child un-warmed the slots and a later read paid 2,100 instead of 100.

* Unrepresentable: `Stmt.toDefunChild` demands `hookInFrame = false` (no `save` encloses a
  `chainCallVeto`), so a callback with the hook inside the child's frame does not emit.
* Proved for ANY hook, at the IR (`hook_survives_rollback`, and `hook_in_frame_is_undone`:
  the wrong order loses it) and for the CALL family and CREATE
  (`call_failure_keeps_hook`, `create_failure_keeps_hook`): when the child fails, the
  caller's world is exactly the post-hook world (CREATE: with its own warm-up of the new
  address and the creator's nonce bump), so the hook's effects stay and the child's go.
* Arc's hook (`arcFrameInit`, the reads of `check_blocklist_and_create_log` with
  `runFrameInitCheck`'s verdict): after a value-bearing CALL whose child fails, both
  parties' blocklist slots are warm, and a later read of the sender's is charged the warm
  price (`arc_call_failure_keeps_blocklist_warm`). -/

namespace Evm.CL.FrameHook

open Evm.CL.EffectIR

/-- `h'` has `h`'s world: the state, the destroyed / accessed / created sets, the refund
    counter, the accessed slots, the original values and the facts equal, the EIP-161
    touched set a superset (a failed CALL may keep 0x03 touched). -/
def SameWorld (h h' : HState) : Prop :=
  h'.state = h.state ∧ h'.destroyed = h.destroyed ∧ h'.accessed = h.accessed ∧
  h'.created = h.created ∧ h'.refund = h.refund ∧ h'.slots = h.slots ∧ h'.origs = h.origs ∧
  h'.facts = h.facts ∧ ∀ a, a ∈ h.touched → a ∈ h'.touched

theorem mem_insertSet {l : List Evm.Address} {a : Evm.Address} (b : Evm.Address) (h : a ∈ l) :
    a ∈ insertSet l b := by
  unfold insertSet; split <;> simp [h]

/-! ## The IR, for any hook -/

theorem WExp.eval_snaps (c : Ctx) (f : String → HState) (h : HState) (w : WExp) :
    w.eval { c with snaps := f } h = w.eval c h := by
  induction w <;> simp [WExp.eval, AExp.eval, *]

/-- The probe does not read the save points. -/
theorem frameInitRun_snaps (c : Ctx) (f : String → HState) (g s d w h) :
    Ctx.frameInitRun { c with snaps := f } g s d w h = c.frameInitRun g s d w h := by
  have hb : ∀ p : BExp, p.eval { c with snaps := f } h = p.eval c h := by
    intro p; induction p <;> simp [BExp.eval, WExp.eval_snaps, *] <;> rfl
  simp [Ctx.frameInitRun, hb, WExp.eval_snaps, AExp.eval]

/-- **Hook, then save point**: whatever the child does (`t`), rolling back to the save point
    returns to the post-hook world. -/
theorem hook_survives_rollback (c : Ctx) (h : HState) (g s d w r v x t)
    (hv : (c.frameInitRun g s d w h).2 = none) :
    SameWorld (c.frameInitRun g s d w h).1
      ((Stmt.chainCallVeto g s d w r v (.save x (.seq t (.rollback x)))).run c h) := by
  rcases hp : c.frameInitRun g s d w h with ⟨h1, _ | o⟩
  · simp [Stmt.run, hp, SameWorld]
  · simp [hp] at hv

/-- **The bug is real**: with the hook inside the frame (after the save point), the rollback
    returns to the PRE-hook world, the hook's effects gone; such a term does not emit. -/
theorem hook_in_frame_is_undone (c : Ctx) (h : HState) (g s d w r v x t)
    (hv : (c.frameInitRun g s d w h).2 = none) :
    SameWorld h ((Stmt.save x (.chainCallVeto g s d w r v (.seq t (.rollback x)))).run c h) ∧
      (Stmt.save x (.chainCallVeto g s d w r v (.seq t (.rollback x)))).hookInFrame = true := by
  refine ⟨?_, by simp [Stmt.hookInFrame]⟩
  rcases hp : c.frameInitRun g s d w h with ⟨h1, _ | o⟩
  · simp [Stmt.run, frameInitRun_snaps, hp, SameWorld]
  · simp [hp] at hv

/-! ## The CALL family -/

section call
open Evm.CL.EffectCall

/-- A failed child (halt or REVERT): the caller's world is the save point's. -/
theorem call_finish_fail (c : Ctx) (h : HState) (hr : (c.res "r").isErr ∨ (c.res "r").isRev) :
    SameWorld (c.snaps "snap") (finishClosed c h) := by
  unfold finishClosed
  cases hc : c.res "r" with
  | err =>
    simp only [ChildRes.strip]
    split <;> (try unfold touchH) <;> (try split) <;> simp [SameWorld] <;>
      exact fun a ha => mem_insertSet _ ha
  | ok h' g o rv =>
    cases rv
    · simp [hc, ChildRes.isErr, ChildRes.isRev] at hr
    · simp only [ChildRes.strip]
      split <;> (try unfold touchH) <;> (try split) <;> simp [SameWorld] <;>
        exact fun a ha => mem_insertSet _ ha

/-- **A CALL's hook survives its child's failure, the child's effects do not.** For any
    hook: once the plan fits, if the child (or the precompile) fails — or the hook vetoes, or
    the fail-fast refuses — the caller's world is exactly the post-hook world. -/
theorem call_failure_keeps_hook (c : Ctx) (h : HState)
    (hg : ¬ c.nat "avail" < c.nat "charge" + c.nat "fwd")
    (hfail : ∀ h' g, (c.child h' g).isErr ∨ (c.child h' g).isRev)
    (hpre : ∀ h' g, (preRes c h' (c.addr "to") g).isErr) :
    SameWorld (c.frameInitRun (.and (.kindEq 0) (.pos value)) self to value h).1
      (afterPlan.run c h) := by
  unfold afterPlan
  rcases hp : c.frameInitRun (.and (.kindEq 0) (.pos value)) self to value h with ⟨h1, _ | o⟩
  · simp only [Stmt.run, GExp.eval, hg, ite_false, hp]
    split
    · simp [SameWorld]
    · rw [proceed_run, dispatch_run]
      split
      · refine (congrArg (SameWorld · _) (by simp)).mpr (call_finish_fail _ _ (Or.inl ?_))
        simp only [↓reduceIte]; exact hpre _ _
      · refine (congrArg (SameWorld · _) (by simp)).mpr (call_finish_fail _ _ ?_)
        simp only [↓reduceIte]; exact hfail _ _
  · simp [Stmt.run, GExp.eval, hg, hp, SameWorld]

end call

/-! ## CREATE -/

section create
open Evm.CL.EffectCreate

theorem create_finish_fail (c : Ctx) (h : HState) (hr : (c.res "r").isErr ∨ (c.res "r").isRev) :
    SameWorld (c.snaps "snap") (finishClosed c h) := by
  unfold finishClosed
  cases hc : c.res "r" with
  | err => simp [failSt, SameWorld]
  | ok h' g o rv =>
    cases rv
    · simp [hc, ChildRes.isErr, ChildRes.isRev] at hr
    · simp [SameWorld]

/-- **A CREATE's hook survives its child's failure, the child's effects do not.** For any
    hook: once the base fits and the init code is not oversize, if the init code fails, the
    creator's world is the post-hook world (a veto, the fail-fast) or that world with the new
    address warmed and the creator's nonce bumped (`hbOf`; a collision, a failed child). -/
theorem create_failure_keeps_hook (c : Ctx) (h : HState)
    (hg : ¬ c.nat "gas" < c.nat "base") (hov : c.bool "oversize" = false)
    (hfail : ∀ h' g, (c.child h' g).isErr ∨ (c.child h' g).isRev) :
    SameWorld (c.frameInitRun (.pos value) self new value h).1 (term.run c h) ∨
      SameWorld (hbOf c (c.frameInitRun (.pos value) self new value h).1) (term.run c h) := by
  have hov' : BExp.eval c h (.var "oversize") = false := hov
  unfold term
  rcases hp : c.frameInitRun (.pos value) self new value h with ⟨h1, _ | o⟩
  · simp only [Stmt.run, GExp.eval, hg, hov', ite_false, Bool.false_eq_true, hp]
    rcases Bool.eq_false_or_eq_true (BExp.eval c h1
      ((BExp.var "deep").or ((BExp.wlt (WExp.balance self) value).or (BExp.nonceMax self)))) with hff | hff
    · left; simp only [hff, ite_true]; simp [SameWorld]
    · simp only [hff, Bool.false_eq_true, ite_false]
      right
      unfold afterFailFast
      rw [afterWarm_run]
      cases hc : (c1Of c h1).bool "coll"
      · rw [afterBump_proceed _ _ hc, proceed_run, runInit_run]
        refine (congrArg (SameWorld · _) (by simp)).mpr (create_finish_fail _ _ ?_)
        simp only [↓reduceIte]; exact hfail _ _
      · rw [afterBump_coll _ _ hc]; simp [SameWorld]
  · left; simp [Stmt.run, GExp.eval, hg, hov', hp, SameWorld]

end create

/-! ## Arc's blocklist hook -/

section arc
open Evm.Arc.Spec.NativeCoin

/-- One unmetered blocklist read (arc-node `is_address_blocklisted`, a `journal.sload`): the
    control contract and the slot of `a` (`slot`: the `isBlocklisted` mapping's,
    keccak(pad(a) ‖ pad(2)) — the seam's `arc-blocklist-slot`) warm; is it set? -/
def arcRead (slot : Evm.Address → Evm.U256) (h : HState) (a : Evm.Address) : HState × Bool :=
  let k := (nativeCoinControlAddress, slot a)
  ({ h with accessed := insertSet h.accessed nativeCoinControlAddress,
            slots := Evm.Frontier.Vm.Tx.insSlot h.slots k },
   decide (h.state.getStorage nativeCoinControlAddress (slot a) ≠ 0))

/-- Arc's frame-init hook. First CallFrom's caller gate (from Zero7, when the frame targets
    0x1800…0003; `NativeCoin.runCallFrom`): a caller outside it (`allowed`) is refused for
    `subcallDispatchCost` with no read. Then the frame check: no read when either party is the
    zero address; the sender's slot, then — unless the sender is blocked — the recipient's;
    the verdict is `runFrameInitCheck`'s (`enc`: the revert's output, the seam's
    `arc-revert-bytes`), at no gas; an allowed CallFrom that passes it is then refused for its
    value (`runCallFrom`'s `hasValue` step), again `subcallDispatchCost`. The
    destructed-target probe warms nothing from Zero7 (`frameInitWarmsTarget`). -/
def arcFrameInit (slot : Evm.Address → Evm.U256) (enc : Option String → Evm.Bytes)
    (zero7 : Bool) (allowed : Evm.Address → Bool) : FrameInit :=
  fun s d _ h =>
    let cf := zero7 && decide (d = callFromAddress)
    if cf && !allowed s then (h, some (enc (some "unauthorized caller"), subcallDispatchCost)) else
    let (h1, fb) := arcRead slot h s
    let (h2, tb) := arcRead slot h1 d
    let v := runFrameInitCheck
      { fromZero := decide (s = 0), toZero := decide (d = 0), fromBlocked := fb, toBlocked := tb,
        toDestructed := h.destroyed.contains d, selfTransfer := decide (s = d) }
    (if s = 0 ∨ d = 0 then h else if fb then h1 else h2,
     match v with
     | .revert m => some (enc m, 0)
     | .proceed _ =>
       if cf then some (enc (some "subcall precompiles do not support value transfers"), subcallDispatchCost)
       else none)

/-- **CallFrom's gate comes first.** A value-bearing CALL to CallFrom from a caller outside
    the registry: the hook reads nothing (the caller's slots stay as they were, no blocklist
    slot is warmed) and the CALL costs its plan less the stipend plus the 100 of the refusal —
    whatever the caller's balance (no balance or depth check is reached). -/
theorem arc_callfrom_gate_first (slot : Evm.Address → Evm.U256) (enc : Option String → Evm.Bytes)
    (allowed : Evm.Address → Bool) (c : Ctx) (h : HState)
    (hk : c.frameInit = some (arcFrameInit slot enc true allowed))
    (hkind : c.nat "kind" = 0) (hval : c.word "value" ≠ 0)
    (hto : c.addr "to" = callFromAddress) (hna : allowed (c.addr "self") = false)
    (hg : ¬ c.nat "avail" < c.nat "charge" + c.nat "fwd") :
    let R := EffectCall.afterPlan.run c h
    R.slots = h.slots ∧ R.accessed = h.accessed ∧
    R.gas = h.gas + (c.nat "charge" - c.nat "stip" + subcallDispatchCost) := by
  intro R
  have hguard : ((BExp.kindEq 0).and (BExp.pos EffectCall.value)).eval c h = true := by
    simp [BExp.eval, WExp.eval, hkind]; exact decide_eq_true hval
  have hfi : c.frameInitRun (.and (.kindEq 0) (.pos EffectCall.value)) EffectCall.self EffectCall.to
      EffectCall.value h = (h, some (enc (some "unauthorized caller"), subcallDispatchCost)) := by
    simp [Ctx.frameInitRun, hk, hguard, arcFrameInit, AExp.eval, hto, hna]
  simp [R, EffectCall.afterPlan, Stmt.run, GExp.eval, hg, hfi, EffectCall.charge, EffectCall.stip]
  rfl

/-- **The regression, closed.** On Arc, a value-bearing CALL between non-zero parties, the
    sender not blocked, whose child fails: both blocklist slots are warm in the caller, and a
    later read of the sender's — NativeCoinAuthority's `transfer` (`slotReadGas`) or an
    SLOAD at Berlin+ — is charged the warm price, 100. -/
theorem arc_call_failure_keeps_blocklist_warm (slot : Evm.Address → Evm.U256)
    (enc : Option String → Evm.Bytes) (c : Ctx) (h : HState)
    (zero7 : Bool) (allowed : Evm.Address → Bool)
    (hk : c.frameInit = some (arcFrameInit slot enc zero7 allowed))
    (hkind : c.nat "kind" = 0) (hval : c.word "value" ≠ 0)
    (hs : c.addr "self" ≠ 0) (hd : c.addr "to" ≠ 0)
    (hcf : ¬ (zero7 = true ∧ c.addr "to" = callFromAddress ∧ allowed (c.addr "self") = false))
    (hfb : h.state.getStorage nativeCoinControlAddress (slot (c.addr "self")) = 0)
    (hg : ¬ c.nat "avail" < c.nat "charge" + c.nat "fwd")
    (hfail : ∀ h' g, (c.child h' g).isErr ∨ (c.child h' g).isRev)
    (hpre : ∀ h' g, (EffectCall.preRes c h' (c.addr "to") g).isErr) :
    let R := EffectCall.afterPlan.run c h
    (nativeCoinControlAddress, slot (c.addr "self")) ∈ R.slots ∧
    (nativeCoinControlAddress, slot (c.addr "to")) ∈ R.slots ∧
    slotReadGas (!R.slots.contains (nativeCoinControlAddress, slot (c.addr "self"))) = warmReadGas ∧
    ∀ c' : Ctx, c'.fork ≥ 10 → c'.addr "self" = nativeCoinControlAddress →
      c'.word "key" = slot (c.addr "self") →
      (EffectSload.term.run c' R).gas = R.gas + Evm.Berlin.Vm.Gas.warmAccess := by
  intro R
  have hw := call_failure_keeps_hook c h hg hfail hpre
  have hsl : R.slots = (c.frameInitRun (.and (.kindEq 0) (.pos EffectCall.value))
      EffectCall.self EffectCall.to EffectCall.value h).1.slots := hw.2.2.2.2.2.1
  have ins : ∀ l (p q : Evm.Address × Evm.U256), p ∈ l ∨ p = q → p ∈ Evm.Frontier.Vm.Tx.insSlot l q := by
    intro l p q hpq; unfold Evm.Frontier.Vm.Tx.insSlot; split <;> rcases hpq with hp | hp <;> simp_all
  have hguard : ((BExp.kindEq 0).and (BExp.pos EffectCall.value)).eval c h = true := by
    simp [BExp.eval, WExp.eval, hkind]; exact decide_eq_true hval
  have hfi : (c.frameInitRun (.and (.kindEq 0) (.pos EffectCall.value)) EffectCall.self EffectCall.to
      EffectCall.value h).1.slots = Evm.Frontier.Vm.Tx.insSlot (Evm.Frontier.Vm.Tx.insSlot h.slots
        (nativeCoinControlAddress, slot (c.addr "self"))) (nativeCoinControlAddress, slot (c.addr "to")) := by
    have hz : ¬ (c.addr "self" = 0#160 ∨ c.addr "to" = 0#160) := fun h' => h'.elim hs hd
    simp only [Ctx.frameInitRun, hk, hguard, ite_true, arcFrameInit]
    split
    · rename_i hc
      simp only [AExp.eval, Bool.and_eq_true, Bool.not_eq_true'] at hc
      exact absurd ⟨hc.1.1, of_decide_eq_true hc.1.2, hc.2⟩ hcf
    · simp [arcRead, AExp.eval, hfb, hz]
  have h1 : (nativeCoinControlAddress, slot (c.addr "self")) ∈ R.slots ∧
      (nativeCoinControlAddress, slot (c.addr "to")) ∈ R.slots := by
    rw [hsl, hfi]
    exact ⟨ins _ _ _ (.inl (ins _ _ _ (.inr rfl))), ins _ _ _ (.inr rfl)⟩
  refine ⟨h1.1, h1.2, by simp [slotReadGas, h1.1], fun c' hf ha hkey => ?_⟩
  simp [EffectSload.term, EffectSload.gas, Stmt.run, BExp.eval, GExp.eval, WExp.eval, AExp.eval,
    hf, ha, hkey, h1.1]

end arc

end Evm.CL.FrameHook

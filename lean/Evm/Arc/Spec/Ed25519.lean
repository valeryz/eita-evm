/-
  Evm.Arc.Spec.Ed25519 — Arc's Ed25519 precompile (0x1800…0006), clause by clause.

  Source: arc-node v0.9.0 crates/precompiles/src/ed25519.rs (`run` L109-120, `try_verify`
  L122-156); line refs below are that file. Registered from Zero9 only
  (`ed25519_enabled` L43-45, precompile_provider.rs:71-73): before it the address runs its
  genesis placeholder (0xEF on mainnet), which halts and burns the forwarded gas. It is in
  the provider's dynamic lookup, like PQ, so it is not in the EIP-2929 warm set.

    verifyEd25519(bytes vk, bytes message, bytes sig) → bool

  Unlike PQ, the length checks come BEFORE the verification charge (L134-139): a wrong
  length costs the 200-gas early penalty however long the message is. After the charge the
  gas no longer depends on anything but the message length: the key admission
  (`arc_shared::consensus_key::check_consensus_key`, crates/shared/src/consensus_key.rs:68-82)
  and the ZIP-215 verdict (`ed25519-consensus` 2.1.0) are OBSERVED inputs here, and the
  obligation they carry is discharged by linking the same crates in rust/pq, as for PQ.
-/

import Evm.Arc.Spec.NativeCoin
import Evm.CL.GasEmit

namespace Evm.Arc.Spec.Ed25519

open Evm.Arc.Spec.NativeCoin (Outcome step earlyRevert earlyRevertPenalty)
open Evm.CL.GasEmit (Expr mkEnv)

/-- `ED25519_ADDRESS` (L40). -/
def ed25519Address : Nat := 0x1800000000000000000000000000000000000006

/-- `verifyEd25519(bytes,bytes,bytes)`, `IEd25519::verifyEd25519Call::SELECTOR` (pinned by
    the upstream test `interface_signature_and_selector_are_pinned`). -/
def selVerifyEd25519 : Nat := 0x17046c15

/-- `VERIFY_BASE_GAS` (L51) and `GAS_PER_MSG_WORD` (L55). -/
def verifyBaseGas : Nat := 25000
def gasPerMsgWord : Nat := 22

/-- `VK_LEN` / `SIG_LEN` (L57-58). -/
def vkLen  : Nat := 32
def sigLen : Nat := 64

/-- `verify_gas` (L85-90): base plus 22 per started 32-byte word. Upstream saturates at
    `u64::MAX`; a pool is a u64, so a saturated cost and the exact one both halt. -/
def verifyGasOf (msgLen : Nat) : Nat := verifyBaseGas + ((msgLen + 31) / 32) * gasPerMsgWord

/-- `check_consensus_key`'s verdict (consensus_key.rs:68-82), in its check order: decompress,
    canonical re-encoding, small order, torsion-free. -/
inductive KeyVerdict where
  | admitted | notOnCurve | nonCanonical | smallOrder | mixedOrder
  deriving DecidableEq, Repr

/-- `key_rejection_reason` (L92-99). -/
def keyRejection : KeyVerdict → Option String
  | .admitted     => none
  | .notOnCurve   => some "Invalid verifying key"
  | .nonCanonical => some "Non-canonical verifying key"
  | .smallOrder   => some "Small-order verifying key"
  | .mixedOrder   => some "Mixed-order verifying key"

/-- What the host observes, in source order. `decodeOk` is the borrowed ABI decode
    (`abi_decode_raw_borrowed`, L129-133), the same decoder PQ uses. -/
structure Ed25519View where
  gas        : Nat
  inputLen   : Nat
  selectorOk : Bool
  decodeOk   : Bool
  vkLenObs   : Nat
  msgLen     : Nat
  sigLenObs  : Nat
  key        : KeyVerdict   -- check_consensus_key (rust/pq, curve25519-dalek-ng)
  isValid    : Bool         -- ZIP-215 verification (rust/pq, ed25519-consensus)
  deriving Repr

/-- The precompile, clause by clause (L109-156). -/
def run (v : Ed25519View) : Outcome :=
  let s0 : Nat × Nat := (0, v.gas)
  if v.inputLen < 4 then
    earlyRevert s0 "Input too short"                          -- L112
  else if !v.selectorOk then
    earlyRevert s0 "Invalid selector"                         -- L116-118
  else if !v.decodeOk then
    earlyRevert s0 "Execution reverted"                       -- L129-132
  else if v.vkLenObs ≠ vkLen then
    earlyRevert s0 "Invalid verifying key length"             -- L136-137
  else if v.sigLenObs ≠ sigLen then
    earlyRevert s0 "Invalid signature length"                 -- L138-139
  else
    match step s0 (verifyGasOf v.msgLen) with                 -- L141
    | none => .oog
    | some s1 =>
      match keyRejection v.key with
      | some msg => .revert s1.1 msg                          -- L145 (L147 unreachable)
      | none => .success s1.1 v.isValid                       -- L150-155

/-! ## The host's gas expressions (emitted to `src/generated/host.lisp`) -/

def verifyGas : Expr := .add (.lit verifyBaseGas) (.mul (.lit gasPerMsgWord) (.var "msg-words"))
def vkLenExpr  : Expr := .lit vkLen
def sigLenExpr : Expr := .lit sigLen

theorem verifyGas_eq (n : Nat) :
    verifyGas.eval (mkEnv [("msg-words", (n + 31) / 32)]) = verifyGasOf n := by
  simp [verifyGas, verifyGasOf, Expr.eval, mkEnv, Nat.mul_comm]

/-! ## Upstream's vectors -/

/-- A valid signature over a one-byte message (RFC 8032 §7.1 TEST 2), ample gas. -/
def rfc8032Test2 : Ed25519View :=
  { gas := 100000, inputLen := 4 + 96 + 3 * 32 + 32 + 32 + 64, selectorOk := true,
    decodeOk := true, vkLenObs := 32, msgLen := 1, sigLenObs := 64,
    key := .admitted, isValid := true }

/-- `valid_signature_charges_base_and_word_gas`: 0, 32 and 33 bytes. -/
example : verifyGasOf 0 = 25000 := by decide
example : verifyGasOf 32 = 25022 := by decide
example : verifyGasOf 33 = 25044 := by decide
example : run rfc8032Test2 = .success 25022 true := by decide
/-- The verdict does not move the gas. -/
example : run { rfc8032Test2 with isValid := false } = .success 25022 false := by decide
/-- `gas_below_verify_cost_halts_out_of_gas`. -/
example : run { rfc8032Test2 with gas := 25021 } = .oog := by decide
example : run { rfc8032Test2 with gas := 25022 } = .success 25022 true := by decide
/-- `dispatch_failure_reverts_with_penalty` and `abi_error_reverts_with_penalty`. -/
example : run { rfc8032Test2 with inputLen := 2 } = .revert 200 "Input too short" := by decide
example : run { rfc8032Test2 with selectorOk := false } = .revert 200 "Invalid selector" := by decide
example : run { rfc8032Test2 with decodeOk := false } = .revert 200 "Execution reverted" := by decide
example : run { rfc8032Test2 with selectorOk := false, gas := 199 } = .oog := by decide
/-- `wrong_length_reverts_with_early_penalty`: vk before sig, both before the key policy and
    before any message gas (a 64 KiB message still costs 200). -/
example : run { rfc8032Test2 with vkLenObs := 31, sigLenObs := 63, msgLen := 65536 }
        = .revert 200 "Invalid verifying key length" := by decide
example : run { rfc8032Test2 with sigLenObs := 65, key := .smallOrder, msgLen := 65536 }
        = .revert 200 "Invalid signature length" := by decide
example : run { rfc8032Test2 with vkLenObs := 33, gas := 199 } = .oog := by decide
/-- `small_order_key_reverts_although_consensus_verifier_accepts` and
    `rejected_key_reverts_after_verify_gas`: after the charge, with distinct messages. -/
example : run { rfc8032Test2 with key := .smallOrder } = .revert 25022 "Small-order verifying key" := by decide
example : run { rfc8032Test2 with key := .nonCanonical } = .revert 25022 "Non-canonical verifying key" := by decide
example : run { rfc8032Test2 with key := .mixedOrder } = .revert 25022 "Mixed-order verifying key" := by decide
example : run { rfc8032Test2 with key := .notOnCurve } = .revert 25022 "Invalid verifying key" := by decide

/-- Gas of an outcome, `none` for a halt (which consumes the whole pool). -/
def gasOf : Outcome → Option Nat
  | .success g _ => some g
  | .revert  g _ => some g
  | .oog         => none

/-- Charging order: once dispatch, decode and both lengths pass and the pool covers the
    charge, the gas used is `verify_gas(message.len())` on every remaining path, whatever the
    key verdict and the signature verdict. -/
theorem gas_is_verify_gas (v : Ed25519View)
    (h4 : 4 ≤ v.inputLen) (hs : v.selectorOk = true) (hd : v.decodeOk = true)
    (hk : v.vkLenObs = vkLen) (hsl : v.sigLenObs = sigLen) (hg : verifyGasOf v.msgLen ≤ v.gas) :
    gasOf (run v) = some (verifyGasOf v.msgLen) := by
  have h4' : ¬ v.inputLen < 4 := by omega
  unfold run
  simp only [h4', hs, hd, hk, hsl, Bool.not_true, Bool.false_eq_true, ne_eq, not_true_eq_false,
    ite_false, step, hg, ite_true, Nat.zero_add]
  cases keyRejection v.key <;> simp [gasOf]

/-- A wrong length costs exactly the early penalty, whatever the message length, the key
    and the verdict: the work it would have paid for is never done. -/
theorem wrong_length_costs_penalty (v : Ed25519View)
    (h4 : 4 ≤ v.inputLen) (hs : v.selectorOk = true) (hd : v.decodeOk = true)
    (hl : v.vkLenObs ≠ vkLen ∨ v.sigLenObs ≠ sigLen) (hg : earlyRevertPenalty ≤ v.gas) :
    gasOf (run v) = some earlyRevertPenalty := by
  have h4' : ¬ v.inputLen < 4 := by omega
  unfold run
  simp only [h4', hs, hd, Bool.not_true, Bool.false_eq_true, ite_false]
  by_cases h1 : v.vkLenObs = vkLen
  · have h2 : v.sigLenObs ≠ sigLen := hl.resolve_left (fun h => h h1)
    simp [h1, h2, earlyRevert, step, hg, gasOf]
  · simp [h1, earlyRevert, step, hg, gasOf]

end Evm.Arc.Spec.Ed25519

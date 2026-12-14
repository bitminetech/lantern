import LanternReference.Common
import LanternReference.IsCompoundingWithdrawalCredential
import EthLib.Consensus.Credentials

/-!
EthLib-backed reference and ISA-independent contract for
`lantern_has_compounding_withdrawal_credential` (`docs/reference/helpers.md`,
`EthLib.Consensus.hasCompoundingWithdrawalCredential`).

Role: L1. Calls `lantern_is_compounding_withdrawal_credential` (`<fork>.o`,
electra..gloas × 2 presets). Status `LANTERN_OK` (0) always.
Arguments: `(validator, out)` where `validator` points to a 128-byte `Validator`,
and `out` points to an 8-byte `Boolean` (`0` or `1`).
-/
namespace Lantern.Reference.HasCompoundingWithdrawalCredential

open Lantern.Reference Lantern.Contract Lantern.Models

/-- ABI arguments of `lantern_has_compounding_withdrawal_credential(validator, out)`. -/
structure Args where
  validator : Nat
  out : Nat
  deriving DecidableEq, Repr

/-- Extract the argument register list in core ABI order. -/
def argsList (a : Args) : List Nat := [a.validator, a.out]

/-- Read a `Validator` value from memory at `a` into `EthLib.Consensus.Validator`. -/
def validatorAt (m : Memory) (a : Nat) : EthLib.Consensus.Validator where
  pubkey := ⟨Vector.ofFn fun i : Fin 48 => byteAt m (a + i.val)⟩
  withdrawalCredentials := Vector.ofFn fun i : Fin 32 => byteAt m (a + 48 + i.val)
  effectiveBalance := UInt64.ofNat (u64At m (a + 80))
  slashed := u8At m (a + 88) ≠ 0
  activationEligibilityEpoch := UInt64.ofNat (u64At m (a + 96))
  activationEpoch := UInt64.ofNat (u64At m (a + 104))
  exitEpoch := UInt64.ofNat (u64At m (a + 112))
  withdrawableEpoch := UInt64.ofNat (u64At m (a + 120))

/-- EthLib reference predicate: `EthLib.Consensus.hasCompoundingWithdrawalCredential`. -/
def hasCompoundingBool (m : Memory) (a : Args) : Bool :=
  EthLib.Consensus.hasCompoundingWithdrawalCredential (validatorAt m a.validator)

theorem hasCompoundingBool_eq (m : Memory) (a : Args) :
    hasCompoundingBool m a = decide (m (addr (a.validator + 48)) = 0x02#8) := by
  unfold hasCompoundingBool EthLib.Consensus.hasCompoundingWithdrawalCredential
    EthLib.Consensus.isCompoundingWithdrawalCredential validatorAt
    EthLib.Consensus.COMPOUNDING_WITHDRAWAL_PREFIX
  have h0 : (Vector.ofFn fun i : Fin 32 => byteAt m (a.validator + 48 + i.val))[0] =
      byteAt m (a.validator + 48) := by
    simp [byteAt]
  have h1 : (#v[(0x02 : UInt8)] : Vector UInt8 1)[0] = (0x02 : UInt8) := rfl
  rw [h0, h1]
  change (byteAt m (a.validator + 48) == (⟨0x02#8⟩ : UInt8)) = _
  simp only [BEq.beq, decide_eq_decide]
  exact ⟨fun h => congrArg UInt8.toBitVec h, fun h => congrArg UInt8.ofBitVec h⟩

theorem hasCompoundingBool_eq_isCompounding (m : Memory) (a : Args) :
    hasCompoundingBool m a =
      IsCompoundingWithdrawalCredential.isCompoundingBool m ⟨a.validator + 48, a.out⟩ := by
  rw [hasCompoundingBool_eq, IsCompoundingWithdrawalCredential.isCompoundingBool_eq]

/-- Caller must:
- `validator` is an 8-byte aligned, non-wrapping 128-byte `Validator` buffer.
- `out` is an 8-byte aligned, non-wrapping 8-byte `Boolean` output buffer.
- `out` is byte-disjoint from `validator`. -/
def entry (_m : Memory) (a : Args) : Prop :=
  a.validator % 8 = 0 ∧ Fits a.validator 128 ∧
  a.out % 8 = 0 ∧ Fits a.out 8 ∧
  Apart a.out 8 a.validator 128

/-- Declared readable footprint: the 128-byte `validator` input buffer. -/
def readable (_m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.validator 128 p

/-- Declared writable footprint: the 8-byte `out` buffer. -/
def writable (_m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.out 8 p

/-- Reference behaviour: always returns `LANTERN_OK` (0) and writes `1` or `0` (as u64)
matching `EthLib.Consensus.hasCompoundingWithdrawalCredential`. -/
def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧ HoldsU64 m' a.out (if hasCompoundingBool m a then 1 else 0)

/-- Function contract for `lantern_has_compounding_withdrawal_credential` (`ARCHITECTURE.md` section 8). -/
def spec : Spec Args where
  name := "lantern_has_compounding_withdrawal_credential"
  entry := entry
  readable := readable
  writable := writable
  state := fun _ _ _ => False
  result := result
  sufficient := fun _ _ => True
  secret := fun _ _ _ => False
  callees := ["lantern_is_compounding_withdrawal_credential"]
  stackBound
    | .x86_64, _, _ => 8
    | .arm64, _, _ => 16
    | .riscv64, _, _ => 16

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a s m' _ _ h
  rw [h.1]
  decide

end Lantern.Reference.HasCompoundingWithdrawalCredential

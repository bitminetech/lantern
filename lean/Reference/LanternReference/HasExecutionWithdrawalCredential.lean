import LanternReference.Common
import LanternReference.HasEth1WithdrawalCredential
import LanternReference.HasCompoundingWithdrawalCredential
import EthLib.Consensus.Credentials

/-!
EthLib-backed reference and ISA-independent contract for
`lantern_has_execution_withdrawal_credential` (`docs/reference/block-processing.md`,
`EthLib.Consensus.hasExecutionWithdrawalCredential`).

Role: L1. Calls `lantern_has_eth1_withdrawal_credential` and (when false)
`lantern_has_compounding_withdrawal_credential` (`<fork>.o`, electra..gloas × 2 presets).
Status `LANTERN_OK` (0) always.
Arguments: `(validator, out)` where `validator` points to a 128-byte `Validator`,
and `out` points to an 8-byte `Boolean` (`0` or `1`).
-/
namespace Lantern.Reference.HasExecutionWithdrawalCredential

open Lantern.Reference Lantern.Contract Lantern.Models

/-- ABI arguments of `lantern_has_execution_withdrawal_credential(validator, out)`. -/
structure Args where
  validator : Nat
  out : Nat
  deriving DecidableEq, Repr

/-- Extract the argument register list in core ABI order. -/
def argsList (a : Args) : List Nat := [a.validator, a.out]

/-- Read a `Validator` value from memory at `a` into `EthLib.Consensus.Validator`. -/
def validatorAt (m : Memory) (a : Nat) : EthLib.Consensus.Validator :=
  HasEth1WithdrawalCredential.validatorAt m a

/-- EthLib reference predicate: `EthLib.Consensus.hasExecutionWithdrawalCredential`. -/
def hasExecutionBool (m : Memory) (a : Args) : Bool :=
  EthLib.Consensus.hasExecutionWithdrawalCredential (validatorAt m a.validator)

theorem hasExecutionBool_eq_or (m : Memory) (a : Args) :
    hasExecutionBool m a =
      (HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ ||
       HasCompoundingWithdrawalCredential.hasCompoundingBool m ⟨a.validator, a.out⟩) := by
  rfl

theorem hasExecutionBool_eq (m : Memory) (a : Args) :
    hasExecutionBool m a =
      (decide (m (addr (a.validator + 48)) = 0x01#8) ||
       decide (m (addr (a.validator + 48)) = 0x02#8)) := by
  rw [hasExecutionBool_eq_or,
    HasEth1WithdrawalCredential.hasEth1Bool_eq,
    HasCompoundingWithdrawalCredential.hasCompoundingBool_eq]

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
matching `EthLib.Consensus.hasExecutionWithdrawalCredential`. -/
def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧ HoldsU64 m' a.out (if hasExecutionBool m a then 1 else 0)

/-- Function contract for `lantern_has_execution_withdrawal_credential` (`ARCHITECTURE.md` section 8). -/
def spec : Spec Args where
  name := "lantern_has_execution_withdrawal_credential"
  entry := entry
  readable := readable
  writable := writable
  state := fun _ _ _ => False
  result := result
  sufficient := fun _ _ => True
  secret := fun _ _ _ => False
  callees := ["lantern_has_eth1_withdrawal_credential", "lantern_has_compounding_withdrawal_credential", "lantern_is_compounding_withdrawal_credential"]
  stackBound
    | .x86_64, _, _ => 56
    | .arm64, _, _ => 64
    | .riscv64, _, _ => 64

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a s m' _ _ h
  rw [h.1]
  decide

end Lantern.Reference.HasExecutionWithdrawalCredential

import LanternReference.Common
import LanternReference.HasCompoundingWithdrawalCredential
import EthLib.Consensus.Credentials
import EthLib.Consensus.Preset

/-!
EthLib-backed reference and ISA-independent contract for
`lantern_get_max_effective_balance` (`docs/reference/helpers.md`,
`EthLib.Consensus.getMaxEffectiveBalance`).

Role: L1. Calls `lantern_has_compounding_withdrawal_credential` (`<fork>.o`,
electra..gloas × 2 presets). Status `LANTERN_OK` (0) always.
Arguments: `(validator, out)` where `validator` points to a 128-byte `Validator`,
and `out` points to an 8-byte `u64` (`Gwei`).
-/
namespace Lantern.Reference.GetMaxEffectiveBalance

open Lantern.Reference Lantern.Contract Lantern.Models

/-- ABI and preset arguments of `lantern_get_max_effective_balance(validator, out)`. -/
structure Args where
  preset : Preset := .mainnet
  validator : Nat
  out : Nat
  deriving DecidableEq, Repr

/-- Extract the argument register list in core ABI order. -/
def argsList (a : Args) : List Nat := [a.validator, a.out]

/-- Map `Lantern.Models.Preset` to `EthLib.Consensus.Preset`. -/
def toEthLibPreset : Preset → EthLib.Consensus.Preset
  | .mainnet => EthLib.Consensus.Preset.mainnet
  | .minimal => EthLib.Consensus.Preset.minimal

/-- Read a `Validator` value from memory at `a` into `EthLib.Consensus.Validator`. -/
def validatorAt (m : Memory) (a : Nat) : EthLib.Consensus.Validator :=
  HasCompoundingWithdrawalCredential.validatorAt m a

/-- EthLib reference value: `(EthLib.Consensus.getMaxEffectiveBalance (toEthLibPreset p) (validatorAt m a)).toNat`. -/
def maxEffectiveBalance (p : Preset) (m : Memory) (a : Nat) : Nat :=
  (EthLib.Consensus.getMaxEffectiveBalance (toEthLibPreset p) (validatorAt m a)).toNat

private theorem maxElectra_eq (p : Preset) :
    (toEthLibPreset p).MAX_EFFECTIVE_BALANCE_ELECTRA.toNat = 2048000000000 := by
  cases p <;> decide

private theorem minActivation_eq (p : Preset) :
    (toEthLibPreset p).MIN_ACTIVATION_BALANCE.toNat = 32000000000 := by
  cases p <;> decide

theorem maxEffectiveBalance_eq (p : Preset) (m : Memory) (a out : Nat) :
    maxEffectiveBalance p m a =
      if HasCompoundingWithdrawalCredential.hasCompoundingBool m ⟨a, out⟩
      then 2048000000000 else 32000000000 := by
  unfold maxEffectiveBalance EthLib.Consensus.getMaxEffectiveBalance
  change (if HasCompoundingWithdrawalCredential.hasCompoundingBool m ⟨a, out⟩
      then (toEthLibPreset p).MAX_EFFECTIVE_BALANCE_ELECTRA
      else (toEthLibPreset p).MIN_ACTIVATION_BALANCE).toNat = _
  cases HasCompoundingWithdrawalCredential.hasCompoundingBool m ⟨a, out⟩
  · simp [minActivation_eq p]
  · simp [maxElectra_eq p]

theorem maxEffectiveBalance_lt (p : Preset) (m : Memory) (a : Nat) :
    maxEffectiveBalance p m a < 2 ^ 64 := by
  rw [maxEffectiveBalance_eq p m a 0]
  cases HasCompoundingWithdrawalCredential.hasCompoundingBool m ⟨a, 0⟩ <;> decide

/-- Caller must:
- `validator` is an 8-byte aligned, non-wrapping 128-byte `Validator` buffer.
- `out` is an 8-byte aligned, non-wrapping 8-byte `u64` output buffer.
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

/-- Reference behaviour: always returns `LANTERN_OK` (0) and writes
`EthLib.Consensus.getMaxEffectiveBalance` as an 8-byte little-endian `u64` to `out`. -/
def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧ HoldsU64 m' a.out (maxEffectiveBalance a.preset m a.validator)

/-- Function contract for `lantern_get_max_effective_balance` (`ARCHITECTURE.md` section 8). -/
def spec : Spec Args where
  name := "lantern_get_max_effective_balance"
  entry := entry
  readable := readable
  writable := writable
  state := fun _ _ _ => False
  resourceFootprint := fun _ _ _ => False
  result := result
  sufficient := fun _ _ => True
  secret := fun _ _ _ => False
  callees := ["lantern_has_compounding_withdrawal_credential", "lantern_is_compounding_withdrawal_credential"]
  effects := fun _ _ _ effs => effs = []
  stackBound
    | .x86_64, _, _ => 40
    | .arm64, _, _ => 48
    | .riscv64, _, _ => 48

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a s m' _ _ h
  rw [h.1]
  decide

end Lantern.Reference.GetMaxEffectiveBalance

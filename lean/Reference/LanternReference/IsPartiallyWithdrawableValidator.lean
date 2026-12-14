import LanternReference.Common
import LanternReference.HasEth1WithdrawalCredential
import LanternReference.HasExecutionWithdrawalCredential
import LanternReference.GetMaxEffectiveBalance
import EthLib.Consensus.Transition.Withdrawals

/-!
EthLib-backed reference and ISA-independent contract for
`lantern_is_partially_withdrawable_validator` (`docs/reference/block-processing.md`,
`EthLib.Consensus.isPartiallyWithdrawableValidator`).

Role: L1 (`<fork>.o`, capella..gloas × 2 presets).
- Capella/Deneb: calls `lantern_has_eth1_withdrawal_credential` and uses `MAX_EFFECTIVE_BALANCE`.
- Electra/Fulu/Gloas: calls `lantern_get_max_effective_balance` and `lantern_has_execution_withdrawal_credential`.
Status `LANTERN_OK` (0) always.
Arguments: `(validator, balance, out)` where `validator` points to a 128-byte `Validator`,
`balance` points to an 8-byte `Gwei` (`u64`), and `out` points to an 8-byte `Boolean` (`0` or `1`).
-/
namespace Lantern.Reference.IsPartiallyWithdrawableValidator

open Lantern.Reference Lantern.Contract Lantern.Models

/-- ABI, preset, and fork arguments of
`lantern_is_partially_withdrawable_validator(validator, balance, out)`. -/
structure Args where
  preset : Preset := .mainnet
  fork : Fork := .gloas
  validator : Nat
  balance : Nat
  out : Nat
  deriving DecidableEq, Repr

/-- Extract the argument register list in core ABI order. -/
def argsList (a : Args) : List Nat := [a.validator, a.balance, a.out]

/-- Supported forks for `lantern_is_partially_withdrawable_validator` (`capella`..`gloas`). -/
def isSupportedFork : Fork → Bool
  | .capella | .deneb | .electra | .fulu | .gloas => true
  | _ => false

/-- Map `Lantern.Models.Preset` to `EthLib.Consensus.Preset`. -/
def toEthLibPreset : Preset → EthLib.Consensus.Preset
  | .mainnet => EthLib.Consensus.Preset.mainnet
  | .minimal => EthLib.Consensus.Preset.minimal

/-- Read a `Validator` value from memory at `a` into `EthLib.Consensus.Validator`. -/
def validatorAt (m : Memory) (a : Nat) : EthLib.Consensus.Validator :=
  HasEth1WithdrawalCredential.validatorAt m a

/-- Read an 8-byte `Gwei` balance from memory at `a`. -/
def balanceAt (m : Memory) (a : Nat) : EthLib.Consensus.Gwei :=
  UInt64.ofNat (u64At m a)

/-- EthLib reference predicate: `EthLib.Consensus.isPartiallyWithdrawableValidator`. -/
def isPartiallyWithdrawableBool (m : Memory) (a : Args) : Bool :=
  EthLib.Consensus.isPartiallyWithdrawableValidator
    (toEthLibPreset a.preset) (forkToEthLib a.fork)
    (validatorAt m a.validator) (balanceAt m a.balance)

private theorem readLE_lt (m : Memory) (a : Nat) : ∀ w, readLE m a w < 256 ^ w
  | 0 => by simp [readLE]
  | w + 1 => by
    have ih := readLE_lt m (a + 1) w
    have hb : (byteAt m a).toNat < 256 := (byteAt m a).toBitVec.isLt
    simp only [readLE, Nat.pow_succ]
    omega

theorem u64At_lt (m : Memory) (a : Nat) : u64At m a < 2 ^ 64 := by
  have h := readLE_lt m a 8
  have e : (256 : Nat) ^ 8 = 2 ^ 64 := by decide
  simpa [u64At, e] using h

private theorem uint64_ofNat_toNat_eq (n : Nat) (h : n < 2 ^ 64) :
    (UInt64.ofNat n).toNat = n := by
  simp [Nat.mod_eq_of_lt h]

private theorem uint64_eq_iff {x y : UInt64} : x = y ↔ x.toNat = y.toNat :=
  ⟨fun h => h ▸ rfl, fun h => by
    cases x; cases y; exact congrArg UInt64.ofBitVec (BitVec.eq_of_toNat_eq h)⟩

private theorem uint64_lt_iff {x y : UInt64} : x < y ↔ x.toNat < y.toNat :=
  Iff.rfl

private theorem electra_fork_iff (fk : Fork) :
    (EthLib.Base.Fork.pectra ≤ forkToEthLib fk) ↔ (5 ≤ fk.number) := by
  cases fk <;> decide

private theorem maxEffectiveBalancePreElectra_eq (p : Preset) :
    (toEthLibPreset p).MAX_EFFECTIVE_BALANCE = UInt64.ofNat 32000000000 := by
  cases p <;> rfl

/-- Fork-specific withdrawal credential predicate matching the assembly split at Electra. -/
def credFlag (m : Memory) (a : Args) : Bool :=
  if 5 ≤ a.fork.number then
    HasExecutionWithdrawalCredential.hasExecutionBool m ⟨a.validator, a.out⟩
  else
    HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩

/-- Fork-specific maximum effective balance matching the assembly split at Electra. -/
def maxEffVal (m : Memory) (a : Args) : Nat :=
  if 5 ≤ a.fork.number then
    GetMaxEffectiveBalance.maxEffectiveBalance a.preset m a.validator
  else
    32000000000

theorem maxEffVal_lt (m : Memory) (a : Args) : maxEffVal m a < 2 ^ 64 := by
  unfold maxEffVal
  split
  · exact GetMaxEffectiveBalance.maxEffectiveBalance_lt a.preset m a.validator
  · decide

theorem isPartiallyWithdrawableBool_eq (m : Memory) (a : Args) :
    isPartiallyWithdrawableBool m a =
      (credFlag m a &&
        decide (u64At m (a.validator + 80) = maxEffVal m a) &&
        decide (maxEffVal m a < u64At m a.balance)) := by
  unfold isPartiallyWithdrawableBool EthLib.Consensus.isPartiallyWithdrawableValidator
    EthLib.Consensus.hasWithdrawalAddress EthLib.Consensus.withdrawalMaxEffectiveBalance
    credFlag maxEffVal
  simp only [electra_fork_iff]
  by_cases hfk : 5 ≤ a.fork.number
  · simp only [hfk, ↓reduceIte]
    have hCred :
        EthLib.Consensus.hasExecutionWithdrawalCredential (validatorAt m a.validator) =
          HasExecutionWithdrawalCredential.hasExecutionBool m ⟨a.validator, a.out⟩ := rfl
    have hLargest :
        EthLib.Consensus.getMaxEffectiveBalance (toEthLibPreset a.preset) (validatorAt m a.validator) =
          UInt64.ofNat (GetMaxEffectiveBalance.maxEffectiveBalance a.preset m a.validator) := by
      unfold GetMaxEffectiveBalance.maxEffectiveBalance
      have hp : toEthLibPreset a.preset = GetMaxEffectiveBalance.toEthLibPreset a.preset := by
        cases a.preset <;> rfl
      have hv : validatorAt m a.validator = GetMaxEffectiveBalance.validatorAt m a.validator := rfl
      rw [hp, hv]
      exact (UInt64.ofNat_toNat).symm
    have hMaxLt := GetMaxEffectiveBalance.maxEffectiveBalance_lt a.preset m a.validator
    have hEffEq :
        ((validatorAt m a.validator).effectiveBalance ==
          UInt64.ofNat (GetMaxEffectiveBalance.maxEffectiveBalance a.preset m a.validator)) =
          decide (u64At m (a.validator + 80) =
            GetMaxEffectiveBalance.maxEffectiveBalance a.preset m a.validator) := by
      simp only [validatorAt, HasEth1WithdrawalCredential.validatorAt, BEq.beq, uint64_eq_iff,
        uint64_ofNat_toNat_eq _ (u64At_lt m _), uint64_ofNat_toNat_eq _ hMaxLt]
    have hBalLt :
        decide (UInt64.ofNat (GetMaxEffectiveBalance.maxEffectiveBalance a.preset m a.validator) <
          balanceAt m a.balance) =
          decide (GetMaxEffectiveBalance.maxEffectiveBalance a.preset m a.validator <
            u64At m a.balance) := by
      simp only [balanceAt, uint64_lt_iff,
        uint64_ofNat_toNat_eq _ hMaxLt, uint64_ofNat_toNat_eq _ (u64At_lt m _)]
    rw [hCred, hLargest, hEffEq, hBalLt]
  · simp only [hfk, ↓reduceIte]
    have hCred :
        EthLib.Consensus.hasEth1WithdrawalCredential (validatorAt m a.validator) =
          HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ := rfl
    rw [maxEffectiveBalancePreElectra_eq a.preset]
    have hMaxLt : (32000000000 : Nat) < 2 ^ 64 := by decide
    have hEffEq :
        ((validatorAt m a.validator).effectiveBalance == UInt64.ofNat 32000000000) =
          decide (u64At m (a.validator + 80) = 32000000000) := by
      simp only [validatorAt, HasEth1WithdrawalCredential.validatorAt, BEq.beq, uint64_eq_iff,
        uint64_ofNat_toNat_eq _ (u64At_lt m _), uint64_ofNat_toNat_eq _ hMaxLt]
    have hBalLt :
        decide (UInt64.ofNat 32000000000 < balanceAt m a.balance) =
          decide (32000000000 < u64At m a.balance) := by
      simp only [balanceAt, uint64_lt_iff,
        uint64_ofNat_toNat_eq _ hMaxLt, uint64_ofNat_toNat_eq _ (u64At_lt m _)]
    rw [hCred, hEffEq, hBalLt]

/-- Caller must:
- `fork` is one of `capella..gloas`.
- `validator` is an 8-byte aligned, non-wrapping 128-byte `Validator` buffer.
- `balance` is an 8-byte aligned, non-wrapping 8-byte `u64` buffer.
- `out` is an 8-byte aligned, non-wrapping 8-byte `Boolean` output buffer.
- `out` is byte-disjoint from `validator` and `balance`. -/
def entry (_m : Memory) (a : Args) : Prop :=
  isSupportedFork a.fork = true ∧
  a.validator % 8 = 0 ∧ Fits a.validator 128 ∧
  a.balance % 8 = 0 ∧ Fits a.balance 8 ∧
  a.out % 8 = 0 ∧ Fits a.out 8 ∧
  Apart a.out 8 a.validator 128 ∧
  Apart a.out 8 a.balance 8

/-- Declared readable footprint: the 128-byte `validator` and 8-byte `balance` input buffers. -/
def readable (_m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.validator 128 p ∨ Within a.balance 8 p

/-- Declared writable footprint: the 8-byte `out` buffer. -/
def writable (_m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.out 8 p

/-- Reference behaviour: always returns `LANTERN_OK` (0) and writes `1` or `0` (as u64)
matching `EthLib.Consensus.isPartiallyWithdrawableValidator`. -/
def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧ HoldsU64 m' a.out (if isPartiallyWithdrawableBool m a then 1 else 0)

/-- Function contract for `lantern_is_partially_withdrawable_validator` (`ARCHITECTURE.md` section 8). -/
def spec : Spec Args where
  name := "lantern_is_partially_withdrawable_validator"
  entry := entry
  readable := readable
  writable := writable
  state := fun _ _ _ => False
  resourceFootprint _ _ _ := False
  result := result
  sufficient := fun _ _ => True
  secret := fun _ _ _ => False
  callees := [
    "lantern_get_max_effective_balance",
    "lantern_has_eth1_withdrawal_credential",
    "lantern_has_execution_withdrawal_credential",
    "lantern_has_compounding_withdrawal_credential",
    "lantern_is_compounding_withdrawal_credential"
  ]
  effects _ _ _ effs := effs = []
  stackBound
    | .x86_64, _, _ => 120
    | .arm64, _, _ => 128
    | .riscv64, _, _ => 128

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a s m' _ _ h
  rw [h.1]
  decide

end Lantern.Reference.IsPartiallyWithdrawableValidator

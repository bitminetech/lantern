import LanternReference.Common
import LanternReference.HasEth1WithdrawalCredential
import LanternReference.HasExecutionWithdrawalCredential
import EthLib.Consensus.Transition.Withdrawals

/-!
EthLib-backed reference and ISA-independent `Lantern.Contract.Spec` for
`lantern_is_fully_withdrawable_validator` (`docs/reference/block-processing.md`,
`EthLib.Consensus.isFullyWithdrawableValidator`).

Role: L1. Calls `lantern_has_eth1_withdrawal_credential` (`capella..deneb`) or
`lantern_has_execution_withdrawal_credential` (`electra..gloas`) across
`capella..gloas` × `mainnet`/`minimal`. Status `LANTERN_OK` (`0`) always.
Arguments: `(validator, balance, epoch, out)` where `validator` points to a
128-byte `Validator`, `balance` points to an 8-byte `Gwei` (`u64`), `epoch`
points to an 8-byte `Epoch` (`u64`), and `out` points to an 8-byte `Boolean`
(`1` or `0`).
-/
namespace Lantern.Reference.IsFullyWithdrawableValidator

open Lantern.Reference Lantern.Contract Lantern.Models

/-- ABI and fork arguments of
`lantern_is_fully_withdrawable_validator(validator, balance, epoch, out)`. -/
structure Args where
  fork : Fork
  validator : Nat
  balance : Nat
  epoch : Nat
  out : Nat
  deriving DecidableEq, Repr

/-- Extract the argument pointer list in core ABI order
(`validator`, `balance`, `epoch`, `out`). -/
def argsList (a : Args) : List Nat := [a.validator, a.balance, a.epoch, a.out]

/-- Supported forks for `lantern_is_fully_withdrawable_validator` (`capella..gloas`). -/
def isSupportedFork : Fork → Bool
  | .capella | .deneb | .electra | .fulu | .gloas => true
  | _ => false

/-- Whether `fork` is Electra or later (dispatches to `lantern_has_execution_withdrawal_credential`). -/
def isElectraOrLater : Fork → Bool
  | .electra | .fulu | .gloas => true
  | _ => false

/-- Read a `Validator` value from memory at `a` into `EthLib.Consensus.Validator`. -/
def validatorAt (m : Memory) (a : Nat) : EthLib.Consensus.Validator :=
  HasEth1WithdrawalCredential.validatorAt m a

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
  rwa [e] at h

/-- Fork-dispatched withdrawal credential check matching `EthLib.Consensus.hasWithdrawalAddress`. -/
def credBool (m : Memory) (a : Args) : Bool :=
  if isElectraOrLater a.fork then
    HasExecutionWithdrawalCredential.hasExecutionBool m ⟨a.validator, a.out⟩
  else
    HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩

/-- EthLib reference predicate: `EthLib.Consensus.isFullyWithdrawableValidator`. -/
def isFullyWithdrawableBool (m : Memory) (a : Args) : Bool :=
  EthLib.Consensus.isFullyWithdrawableValidator
    (forkToEthLib a.fork)
    (validatorAt m a.validator)
    (UInt64.ofNat (u64At m a.balance))
    (UInt64.ofNat (u64At m a.epoch))

private theorem uint64_ofNat_toNat_eq (n : Nat) (h : n < 2 ^ 64) :
    (UInt64.ofNat n).toNat = n := by
  simp [Nat.mod_eq_of_lt h]

private theorem uint64_le_iff {x y : UInt64} : x ≤ y ↔ x.toNat ≤ y.toNat := by
  rfl

private theorem uint64_lt_iff {x y : UInt64} : x < y ↔ x.toNat < y.toNat := by
  rfl

theorem hasWithdrawalAddress_eq_credBool (m : Memory) (a : Args) :
    EthLib.Consensus.hasWithdrawalAddress (forkToEthLib a.fork) (validatorAt m a.validator) =
      credBool m a := by
  unfold EthLib.Consensus.hasWithdrawalAddress credBool
  cases a.fork <;> simp [forkToEthLib, isElectraOrLater] <;> rfl

theorem isFullyWithdrawableBool_eq (m : Memory) (a : Args) :
    isFullyWithdrawableBool m a =
      (credBool m a &&
        decide (u64At m (a.validator + 120) ≤ u64At m a.epoch) &&
        decide (0 < u64At m a.balance)) := by
  unfold isFullyWithdrawableBool EthLib.Consensus.isFullyWithdrawableValidator
  rw [hasWithdrawalAddress_eq_credBool]
  have hWithdrawable :
      decide ((validatorAt m a.validator).withdrawableEpoch ≤ UInt64.ofNat (u64At m a.epoch)) =
        decide (u64At m (a.validator + 120) ≤ u64At m a.epoch) := by
    simp only [validatorAt, HasEth1WithdrawalCredential.validatorAt, uint64_le_iff,
      uint64_ofNat_toNat_eq _ (u64At_lt m _)]
  have hBal :
      decide ((0 : UInt64) < UInt64.ofNat (u64At m a.balance)) =
        decide (0 < u64At m a.balance) := by
    simp only [uint64_lt_iff, uint64_ofNat_toNat_eq _ (u64At_lt m _)]
    rfl
  rw [hWithdrawable, hBal]

/-- Caller must:
- `a.fork` is in `capella..gloas`.
- `validator` is an 8-byte aligned, non-wrapping 128-byte `Validator` buffer.
- `balance` is an 8-byte aligned, non-wrapping 8-byte `Gwei` buffer.
- `epoch` is an 8-byte aligned, non-wrapping 8-byte `Epoch` buffer.
- `out` is an 8-byte aligned, non-wrapping 8-byte `Boolean` output buffer.
- `out` is byte-disjoint from `validator`, `balance`, and `epoch`. -/
def entry (_m : Memory) (a : Args) : Prop :=
  isSupportedFork a.fork = true ∧
  a.validator % 8 = 0 ∧ Fits a.validator 128 ∧
  a.balance % 8 = 0 ∧ Fits a.balance 8 ∧
  a.epoch % 8 = 0 ∧ Fits a.epoch 8 ∧
  a.out % 8 = 0 ∧ Fits a.out 8 ∧
  Apart a.out 8 a.validator 128 ∧
  Apart a.out 8 a.balance 8 ∧
  Apart a.out 8 a.epoch 8

/-- Declared readable footprint: the 128-byte `validator`, 8-byte `balance`, and 8-byte `epoch` buffers. -/
def readable (_m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.validator 128 p ∨ Within a.balance 8 p ∨ Within a.epoch 8 p

/-- Declared writable footprint: the 8-byte `out` buffer. -/
def writable (_m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.out 8 p

/-- Reference behaviour: always returns `LANTERN_OK` (`0`) and writes `1` or `0` (as u64)
matching `EthLib.Consensus.isFullyWithdrawableValidator`. -/
def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧ HoldsU64 m' a.out (if isFullyWithdrawableBool m a then 1 else 0)

/-- Function contract for `lantern_is_fully_withdrawable_validator` (`ARCHITECTURE.md` section 8). -/
def spec : Spec Args where
  name := "lantern_is_fully_withdrawable_validator"
  entry := entry
  readable := readable
  writable := writable
  state := fun _ _ _ => False
  resourceFootprint _ _ _ := False
  result := result
  sufficient := fun _ _ => True
  secret := fun _ _ _ => False
  callees :=
    ["lantern_has_eth1_withdrawal_credential",
     "lantern_has_execution_withdrawal_credential",
     "lantern_has_compounding_withdrawal_credential",
     "lantern_is_compounding_withdrawal_credential"]
  effects _ _ _ effs := effs = []
  stackBound
    | .x86_64, _, a => if isElectraOrLater a.fork then 120 else 72
    | .arm64, _, a => if isElectraOrLater a.fork then 128 else 64
    | .riscv64, _, a => if isElectraOrLater a.fork then 128 else 64

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a s m' _ _ h
  rw [h.1]
  decide

end Lantern.Reference.IsFullyWithdrawableValidator

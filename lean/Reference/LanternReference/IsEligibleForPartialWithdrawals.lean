import LanternReference.Common
import EthLib.Consensus.Transition.Withdrawals
import EthLib.Consensus.Preset

/-!
EthLib-backed reference and ISA-independent contract for
`lantern_is_eligible_for_partial_withdrawals` (`docs/reference/block-processing.md`,
`EthLib.Consensus.isEligibleForPartialWithdrawals`).

Role: L1. Leaf function (`<fork>.o`, electra..gloas × 2 presets). Status `LANTERN_OK` (0) always.
Arguments: `(validator, balance, out)` where `validator` points to a 128-byte `Validator`,
`balance` points to an 8-byte `Gwei` (`u64`), and `out` points to an 8-byte `Boolean` (`0` or `1`).
-/
namespace Lantern.Reference.IsEligibleForPartialWithdrawals

open Lantern.Reference Lantern.Contract Lantern.Models

/-- ABI, preset, and fork arguments of
`lantern_is_eligible_for_partial_withdrawals(validator, balance, out)`. -/
structure Args where
  preset : Preset
  fork : Fork
  validator : Nat
  balance : Nat
  out : Nat
  deriving DecidableEq, Repr

/-- Extract the argument pointer list in core ABI order (`validator`, `balance`, `out`). -/
def argsList (a : Args) : List Nat := [a.validator, a.balance, a.out]

/-- Map `Lantern.Models.Preset` to `EthLib.Consensus.Preset`. -/
def toEthLibPreset : Preset → EthLib.Consensus.Preset
  | .mainnet => EthLib.Consensus.Preset.mainnet
  | .minimal => EthLib.Consensus.Preset.minimal

/-- Supported forks for `lantern_is_eligible_for_partial_withdrawals` (`electra..gloas`). -/
def isSupportedFork : Fork → Bool
  | .electra | .fulu | .gloas => true
  | _ => false

private theorem readLE_lt (m : Memory) (a : Nat) : ∀ w, readLE m a w < 256 ^ w
  | 0 => by simp [readLE]
  | w + 1 => by
    have ih := readLE_lt m (a + 1) w
    have hb : (byteAt m a).toNat < 256 := (byteAt m a).toBitVec.isLt
    simp only [readLE, Nat.pow_succ]
    omega

theorem u64At_lt (m : Memory) (a : Nat) : u64At m a < 2 ^ 64 := by
  have h := readLE_lt m a 8
  simpa [u64At] using h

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

/-- EthLib reference predicate: `EthLib.Consensus.isEligibleForPartialWithdrawals`. -/
def eligibleBool (m : Memory) (a : Args) : Bool :=
  EthLib.Consensus.isEligibleForPartialWithdrawals
    (toEthLibPreset a.preset) (validatorAt m a.validator) (UInt64.ofNat (u64At m a.balance))

private theorem uint64_ofNat_toNat_eq (n : Nat) (h : n < 2 ^ 64) :
    (UInt64.ofNat n).toNat = n := by
  simp [Nat.mod_eq_of_lt h]

private theorem uint64_le_iff {x y : UInt64} : x ≤ y ↔ x.toNat ≤ y.toNat := by
  rfl

private theorem uint64_lt_iff {x y : UInt64} : x < y ↔ x.toNat < y.toNat := by
  rfl

private theorem minActivationBalance_eq (p : Preset) :
    (toEthLibPreset p).MIN_ACTIVATION_BALANCE = UInt64.ofNat 32000000000 := by
  cases p <;> rfl

private theorem farFutureEpoch_toNat :
    EthLib.Consensus.FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := by
  decide

private theorem balanceThreshold_toNat :
    (UInt64.ofNat 32000000000).toNat = 32000000000 := by
  decide

private theorem uint64_eq_iff {x y : UInt64} : x = y ↔ x.toNat = y.toNat :=
  ⟨fun h => h ▸ rfl, fun h => by
    cases x; cases y; exact congrArg UInt64.ofBitVec (BitVec.eq_of_toNat_eq h)⟩

theorem eligibleBool_eq (m : Memory) (a : Args) :
    eligibleBool m a =
      (decide (u64At m (a.validator + 112) = 2 ^ 64 - 1) &&
        decide (32000000000 ≤ u64At m (a.validator + 80)) &&
        decide (32000000000 < u64At m a.balance)) := by
  unfold eligibleBool EthLib.Consensus.isEligibleForPartialWithdrawals validatorAt
  rw [minActivationBalance_eq]
  have hExit : (UInt64.ofNat (u64At m (a.validator + 112)) == EthLib.Consensus.FAR_FUTURE_EPOCH) =
      decide (u64At m (a.validator + 112) = 2 ^ 64 - 1) := by
    simp only [BEq.beq, uint64_eq_iff,
      uint64_ofNat_toNat_eq _ (u64At_lt m _), farFutureEpoch_toNat]
  have hEff : decide (UInt64.ofNat 32000000000 ≤ UInt64.ofNat (u64At m (a.validator + 80))) =
      decide (32000000000 ≤ u64At m (a.validator + 80)) := by
    simp only [uint64_le_iff, uint64_ofNat_toNat_eq _ (u64At_lt m _), balanceThreshold_toNat]
  have hBal : decide (UInt64.ofNat 32000000000 < UInt64.ofNat (u64At m a.balance)) =
      decide (32000000000 < u64At m a.balance) := by
    simp only [uint64_lt_iff, uint64_ofNat_toNat_eq _ (u64At_lt m _), balanceThreshold_toNat]
  rw [hExit, hEff, hBal]

/-- Caller must:
- `a.fork` is in `electra..gloas`.
- `validator` is an 8-byte aligned, non-wrapping 128-byte `Validator` buffer.
- `balance` is an 8-byte aligned, non-wrapping 8-byte `Gwei` buffer.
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

/-- Reference behaviour: always returns `LANTERN_OK` (`0`) and writes `1` or `0` (as u64)
matching `EthLib.Consensus.isEligibleForPartialWithdrawals`. -/
def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧ HoldsU64 m' a.out (if eligibleBool m a then 1 else 0)

/-- Function contract for `lantern_is_eligible_for_partial_withdrawals` (`ARCHITECTURE.md` section 8). -/
def spec : Spec Args where
  name := "lantern_is_eligible_for_partial_withdrawals"
  entry := entry
  readable := readable
  writable := writable
  state := fun _ _ _ => False
  resourceFootprint _ _ _ := False
  result := result
  sufficient := fun _ _ => True
  secret := fun _ _ _ => False
  callees := []
  effects _ _ _ effs := effs = []
  stackBound
    | .x86_64, _, _ => 8
    | .arm64, _, _ => 0
    | .riscv64, _, _ => 0

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a s m' _ _ h
  rw [h.1]
  decide

end Lantern.Reference.IsEligibleForPartialWithdrawals

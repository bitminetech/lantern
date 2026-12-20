import LanternReference.GetCommitteeCountPerSlot

namespace Lantern.Reference.GetCommitteeCountPerSlot

open Lantern.Models
set_option maxHeartbeats 1200000
open GetActiveValidatorIndices (toEthLibPreset validatorsCountAt validatorAddrAt collectActive)

def active (p : Preset) (m : Memory) (s ep i : Nat) :=
  (collectActive p m s ep 0 i).length

variable {p : Preset} {m : Memory} {s ep i n : Nat}

theorem activeZero : active p m s ep 0 = 0 := rfl

theorem activeBound : active p m s ep i ≤ i :=
  GetActiveValidatorIndices.collectActive_length_le ..

theorem activeStep : active p m s ep (i+1) = active p m s ep i +
    if u64At m (validatorAddrAt p m s i + 104) ≤ u64At m ep ∧
      u64At m ep < u64At m (validatorAddrAt p m s i + 112) then 1 else 0 := by
  rw [active,GetActiveValidatorIndices.collectActive_succ,List.length_append,
    GetActiveValidatorIndices.isValidatorActive,IsActiveValidator.activeBool_eq]
  simp only [active,decide_eq_true_eq]
  split <;> rfl

theorem fraction (h : n < 2^64) :
    (EthLib.Consensus.committeeCountOf (toEthLibPreset p) n.toUInt64).toNat = countOf p n := by
  have ma (x y : UInt64) : (max x y).toNat = max x.toNat y.toNat := by
    change (if x ≤ y then y else x).toNat = _
    split
    next e => exact (Nat.max_eq_right (show x.toNat ≤ y.toNat from e)).symm
    next e => exact (Nat.max_eq_left (Nat.le_of_not_le (show ¬ x.toNat ≤ y.toNat from e))).symm
  have mi (x y : UInt64) : (min x y).toNat = min x.toNat y.toNat := by
    change (if x ≤ y then x else y).toNat = _
    split
    next e => exact (Nat.min_eq_left (show x.toNat ≤ y.toNat from e)).symm
    next e => exact (Nat.min_eq_right (Nat.le_of_not_le (show ¬ x.toNat ≤ y.toNat from e))).symm
  rw [EthLib.Consensus.committeeCountOf,ma,mi,UInt64.toNat_div,UInt64.toNat_div,
    Nat.div_div_eq_div_mul,show n.toUInt64.toNat = n from UInt64.toNat_ofNat_of_lt' h]
  cases p <;> rfl

theorem countFromActive (h : validatorsCountAt p m s < 2^64) :
    (count p m s ep).toNat = countOf p (active p m s ep (validatorsCountAt p m s)) := by
  rw [count,EthLib.Consensus.getCommitteeCountPerSlot]
  rw [GetActiveValidatorIndices.ref_eq_from_registry p m s ep _ rfl,
    GetActiveValidatorIndices.ref_length_eq_collectActive]
  exact fraction (Nat.lt_of_le_of_lt activeBound h)

theorem countForRegistry {fork}
    (state : EthLib.Consensus.BeaconState (toEthLibPreset p) fork)
    (same : state.validators.data = (GetActiveValidatorIndices.stateAt p m s).validators.data) :
    EthLib.Consensus.getCommitteeCountPerSlot state (IsActiveValidator.epochAt m ep) =
      count p m s ep := by
  unfold count EthLib.Consensus.getCommitteeCountPerSlot EthLib.Consensus.getActiveValidatorIndices
  rw [same]

theorem threshold (upper : n < 2 * 2^divisorShift p) : countOf p n = 1 := by
  cases p <;> simp only [countOf,maximum,divisorShift] at * <;> omega

theorem saturated (h : maximum p * 2^divisorShift p ≤ n) : countOf p n = maximum p := by
  cases p <;> simp only [countOf,maximum,divisorShift] at * <;> omega

end Lantern.Reference.GetCommitteeCountPerSlot

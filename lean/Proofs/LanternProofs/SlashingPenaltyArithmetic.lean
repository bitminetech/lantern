import LanternProofs.SlashingPenaltyStake

namespace Lantern.Proofs.ProcessSlashings

open Lantern.Models Lantern.Contract
open Lantern.Reference Lantern.Reference.ProcessSlashings
open EthLib.Consensus (Validator processSlashings getTotalActiveBalance getCurrentEpoch)
open EthLib.Consensus (TransitionError AccessorError getBalance getValidatorAt decreaseBalance
  liftArith liftAccessor applySlashingPenalty applySlashingPenaltyElectra slashingsSum)
open EthLib.Base.Uint64 (toNat_saturatingSub ofNatChecked addChecked mulChecked divChecked)
open GetEligibleValidatorIndices (toEthLibPreset item)

set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {xs ys : Array UInt64} {err : Nat}
variable {m b c : Memory} {a : Args} {s : Pre a} {p n i j k : Nat}


theorem validatorsLt (he : Entry m a) : a.validators < 2^64 := by
  rw [show a.validators = u64At m (field a+8) from he.validators.countEq.symm]
  exact GetTotalActiveBalance.u64At_lt ..

theorem windowEq (a : Args) :
    (toEthLibPreset a.preset).EPOCHS_PER_SLASHINGS_VECTOR.toNat = window a.preset := by
  cases a.preset <;> rfl

theorem factorEq (a : Args) :
    (EthLib.Consensus.parameters (toEthLibPreset a.preset) (forkToEthLib a.fork)).PROPORTIONAL_SLASHING_MULTIPLIER.toNat =
      factor a.preset a.fork := by
  cases a.preset <;> cases a.fork <;> rfl

theorem modernEq (a : Args) : modern a.fork = true ↔ .pectra ≤ forkToEthLib a.fork := by
  cases a.fork <;> decide

theorem incEq (a : Args) : (toEthLibPreset a.preset).EFFECTIVE_BALANCE_INCREMENT = 1000000000 := by
  cases a.preset <;> rfl

theorem dueLt (a : Args) : due a < 2^64 := by
  have h := a.slot.toNat_lt
  unfold due current
  cases a.preset <;> simp only [slots,window] <;> omega

theorem stakeLt (ok : safe a) : stake a < 2^64 := by
  have := ok.1
  unfold stake
  omega

theorem factorPos (a : Args) : 0 < factor a.preset a.fork := by
  cases a.preset <;> cases a.fork <;> decide

theorem rawLe (a : Args) : raw a ≤ scaled a :=
  Nat.le_mul_of_pos_right _ (factorPos a)

theorem rateLt (ok : safe a) : rate a < 2^64 := by
  have lt : adjusted a < 2^64 := Nat.lt_of_le_of_lt (Nat.min_le_left ..) ok.2
  unfold rate
  split
  · exact Nat.lt_of_le_of_lt (Nat.div_le_self ..) lt
  · exact lt

theorem selectedEq (a : Args) (i : Nat) :
    selected a i = true ↔ (item (registry a) i).slashed = true ∧
      due a = (item (registry a) i).withdrawableEpoch.toNat := by
  simp only [selected,slashed,withdraw,Bool.and_eq_true]
  rw [eq_comm (a:=due a)]
  exact and_congr_right fun _ => ⟨of_decide_eq_true,decide_eq_true⟩

theorem balLt (xs : Array UInt64) (j : Nat) : bal xs j < 2^64 :=
  (xs[j]?.getD 0).toNat_lt

theorem getRow (hi : i < a.validators) (eq : s.validators.data = a.items) :
    getValidatorAt s i = .ok (item (registry a) i) := by
  have lt : i < a.items.size := hi
  simp [getValidatorAt,eq,item,registry,lt]

theorem lookup (eq : s.balances.data = xs) (u : UInt64) (hi : u.toNat < xs.size) :
    getBalance s u = .ok (xs[u.toNat]?.getD 0) := by
  unfold getBalance
  rw [eq,Array.getElem?_eq_getElem hi]
  rfl

theorem stateSet (eq : s.balances.data = xs) (u v : UInt64) (hi : u.toNat < xs.size) :
    ∃ bs : Balances a, s.setBalance u v = .ok { s with balances := bs } ∧
      bs.data = xs.setIfInBounds u.toNat v := by
  have lt : u.toNat < s.balances.data.size := by rw [eq];exact hi
  unfold EthLib.Consensus.BeaconState.setBalance
  rw [dite_eq_left lt]
  refine ⟨_,rfl,?_⟩
  change s.balances.data.set u.toNat v lt = _
  simp [Array.setIfInBounds,hi,eq]


theorem lower (hb : s.balances.data = xs) (hi : i < xs.size) (fit : i < 2^64)
    {v : UInt64} (hv : v.toNat = penalty a i) :
    ∃ bs : Balances a, decreaseBalance s (UInt64.ofNat i) v = .ok { s with balances := bs } ∧
      bs.data = debit a i xs := by
  have idx := UInt64.toNat_ofNat_of_lt' fit
  have lt : (UInt64.ofNat i).toNat < xs.size := by rw [idx];exact hi
  let value := UInt64.ofNat (bal xs i - penalty a i)
  have val : EthLib.Base.Uint64.saturatingSub (xs[i]?.getD 0) v = value := by
    have h := balLt xs i
    unfold value
    rw [← UInt64.toNat_inj,toNat_saturatingSub,hv,UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt (Nat.sub_le _ _) h)]
    rfl
  obtain ⟨bs,ok,h⟩ := stateSet hb _ value lt
  rw [idx] at h
  refine ⟨bs,?_,h⟩
  unfold decreaseBalance
  rw [lookup hb _ lt,idx]
  change s.setBalance _ (EthLib.Base.Uint64.saturatingSub (xs[i]?.getD 0) v) = _
  rw [val,ok]

theorem ofIndex (fit : i < 2^64) : ofNatChecked i = .ok (UInt64.ofNat i) := by
  unfold ofNatChecked EthLib.Base.Uint64.ofNat?
  rw [dite_eq_left fit]
  apply congrArg Except.ok
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_ofNat_of_lt' fit]
  rfl

end Lantern.Proofs.ProcessSlashings

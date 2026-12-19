import LanternReference.ProcessSlashings

namespace Lantern.Proofs.ProcessSlashings

open Lantern.Models Lantern.Contract
open Lantern.Reference Lantern.Reference.ProcessSlashings
open EthLib.Consensus (Validator processSlashings getTotalActiveBalance getCurrentEpoch)
open GetEligibleValidatorIndices (toEthLibPreset item)

set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {m b c : Memory} {a : Args} {p n i j k : Nat}


def balance (a : Args) : GetTotalActiveBalance.Args :=
  ⟨a.preset,a.state,a.scratch,a.out,a.fork,a.extent,a.capacity⟩

theorem slotsEq (a : Args) :
    (toEthLibPreset a.preset).SLOTS_PER_EPOCH.toNat = slots a.preset := by
  cases a.preset <;> rfl

theorem slotBounds (a : Args) : slots a.preset = 8 ∨ slots a.preset = 32 := by
  cases a.preset <;> decide

theorem epochEq {s : Pre a} (hs : Matches a s) :
    (getCurrentEpoch s).toNat = current a := by
  unfold getCurrentEpoch EthLib.Consensus.computeEpochAtSlot current
  rw [hs.slot, UInt64.toNat_div, slotsEq]

theorem epochLt (a : Args) : current a < 2^64 :=
  Nat.lt_of_le_of_lt (Nat.div_le_self ..) a.slot.toNat_lt

theorem itemEq (he : Entry m a) (hi : i < a.validators) :
    IsActiveValidator.validatorAt m (record a i) = item (registry a) i :=
  he.validators.records i hi

theorem activationRead (he : Entry m a) (i : Nat) (hi : i < a.validators) :
    u64At m (record a i+104) = (a.activation i).toNat := by
  unfold Args.activation
  rw [← itemEq he hi]
  exact (UInt64.toNat_ofNat_of_lt' (GetTotalActiveBalance.u64At_lt _ _)).symm

theorem exitEpochRead (he : Entry m a) (i : Nat) (hi : i < a.validators) :
    u64At m (record a i+112) = (a.exitEpoch i).toNat := by
  unfold Args.exitEpoch
  rw [← itemEq he hi]
  exact (UInt64.toNat_ofNat_of_lt' (GetTotalActiveBalance.u64At_lt _ _)).symm

theorem effectiveRead (he : Entry m a) (i : Nat) (hi : i < a.validators) :
    u64At m (record a i+80) = (a.effective i).toNat := by
  unfold Args.effective
  rw [← itemEq he hi]
  exact (UInt64.toNat_ofNat_of_lt' (GetTotalActiveBalance.u64At_lt _ _)).symm

theorem withdrawRead (he : Entry m a) (i : Nat) (hi : i < a.validators) :
    u64At m (record a i+120) = withdraw a i := by
  unfold withdraw
  rw [← itemEq he hi]
  exact (UInt64.toNat_ofNat_of_lt' (GetTotalActiveBalance.u64At_lt _ _)).symm

open GetTotalActiveBalance (sumActiveBalances sumActiveBalancesRem validatorEffectiveBalance
  validatorExitEpoch validatorActivationEpoch currentEpoch isActiveAt validatorsCount validatorAddr)

theorem currentEq (he : Entry m a) : currentEpoch m (balance a) = current a := by
  change ComputeEpochAtSlot.ref a.preset (u64At m (a.state+48)) = _
  rw [show u64At m (a.state+48) = a.slot.toNat from he.validators.slotEq,ComputeEpochAtSlot.ref_eq_div _ _ a.slot.toNat_lt]
  unfold current
  cases a.preset <;> rfl

theorem validatorEq (he : Entry m a) (i : Nat) :
    validatorAddr m (balance a) i = record a i := by
  change a.state + u64At m (field a) + 128*i = _
  rw [show u64At m (field a) = a.offset from he.validators.offsetEq]
  rfl

theorem sumEq (he : Entry m a) (le : i+n ≤ a.validators) :
    sumActiveBalancesRem m (balance a) n i = sum a n i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    have hi : i < a.validators := by omega
    have act : validatorActivationEpoch m (balance a) i = (a.activation i).toNat := by
      change u64At m (validatorAddr m (balance a) i+104) = _
      rw [validatorEq he,activationRead he i hi]
    have ex : validatorExitEpoch m (balance a) i = (a.exitEpoch i).toNat := by
      change u64At m (validatorAddr m (balance a) i+112) = _
      rw [validatorEq he,exitEpochRead he i hi]
    have eff : validatorEffectiveBalance m (balance a) i = (a.effective i).toNat := by
      change u64At m (validatorAddr m (balance a) i+80) = _
      rw [validatorEq he,effectiveRead he i hi]
    rw [sumActiveBalancesRem,sum,ih (by omega)]
    simp only [isActiveAt,act,ex,eff,currentEq he,decide_eq_true_eq,term,active]

theorem totalEq (he : Entry m a) : sumActiveBalances m (balance a) = total a := by
  have count : validatorsCount m (balance a) = a.validators := by
    change u64At m (a.state+(GetTotalActiveBalance.validatorsOffset a.preset+8)) = _
    rw [← Nat.add_assoc]
    exact he.validators.countEq
  rw [sumActiveBalances,count]
  exact sumEq he (by omega)


private def strip (v : Validator) : Validator :=
  ⟨⟨Vector.replicate 48 0⟩,Vector.replicate 32 0,v.effectiveBalance,false,0,
    v.activationEpoch,v.exitEpoch,0⟩

private def abstractState (m : Memory) (a : Args) :=
  GetTotalActiveBalance.stateAt a.preset m a.state

private def rowAt (m : Memory) (a : Args) (i : Nat) : Validator :=
  ⟨⟨Vector.replicate 48 0⟩,Vector.replicate 32 0,
   UInt64.ofNat (validatorEffectiveBalance m (balance a) i),false,0,
   UInt64.ofNat (validatorActivationEpoch m (balance a) i),
   UInt64.ofNat (validatorExitEpoch m (balance a) i),0⟩

private theorem projected (he : Entry m a) :
    (abstractState m a).validators.data = a.items.map strip := by
  unfold abstractState GetTotalActiveBalance.stateAt
  change (Array.ofFn (fun i : Fin (validatorsCount m (balance a)) => rowAt m a i.val)) = _
  apply Array.ext
  · simp only [Array.size_ofFn,Array.size_map]
    exact he.validators.countEq
  · intro i _ hi
    rw [Array.size_map] at hi
    simp only [Array.getElem_ofFn,Array.getElem_map]
    have itemAt : item (registry a) i = a.items[i] := by
      simp [item,registry,hi]
    unfold rowAt
    change strip { (item (registry a) i) with
      effectiveBalance := UInt64.ofNat (u64At m (validatorAddr m (balance a) i + 80))
      activationEpoch := UInt64.ofNat (u64At m (validatorAddr m (balance a) i + 104))
      exitEpoch := UInt64.ofNat (u64At m (validatorAddr m (balance a) i + 112)) } = _
    rw [validatorEq he,effectiveRead he i hi,activationRead he i hi,exitEpochRead he i hi]
    simp only [UInt64.ofNat_toNat,Args.effective,Args.activation,Args.exitEpoch,itemAt]

private theorem marked (xs : Array Validator) (flags : Array Bool) :
    EthLib.Consensus.sumMarked (xs.map strip) flags =
      EthLib.Consensus.sumMarked xs flags := by
  unfold EthLib.Consensus.sumMarked
  simp only [← Array.foldl_toList,Array.toList_zip,Array.toList_map]
  generalize xs.toList = vs
  generalize flags.toList = bits
  generalize (0 : Nat) = n
  induction vs generalizing bits n with
  | nil => simp
  | cons v vs ih =>
    cases bits with
    | nil => simp
    | cons h t =>
      simp only [List.map_cons,List.zip_cons_cons,List.foldl_cons]
      exact ih t _

private theorem filtered (xs : List Validator) (ep : UInt64) (k : Nat) :
    ((xs.map strip).zipIdx k).filterMap (fun (v,pos) =>
      if EthLib.Consensus.isActiveValidator v ep then some pos else none) =
    (xs.zipIdx k).filterMap (fun (v,pos) =>
      if EthLib.Consensus.isActiveValidator v ep then some pos else none) := by
  induction xs generalizing k with
  | nil => rfl
  | cons v xs ih =>
    simp only [List.map_cons,List.zipIdx_cons,List.filterMap_cons,ih]
    rfl

theorem stakeEq (he : Entry m a) {s : Pre a} (hs : Matches a s) :
    getTotalActiveBalance s =
      if 2^64 ≤ total a then .error (.balanceOverflow (total a))
      else .ok (UInt64.ofNat (stake a)) := by
  have eq := GetTotalActiveBalance.getTotalActiveBalance_eq m (balance a)
  unfold GetTotalActiveBalance.expectedTotalActiveBalance at eq
  rw [totalEq he] at eq
  refine Eq.trans ?_ eq
  change getTotalActiveBalance s = getTotalActiveBalance (abstractState m a)
  have ep : getCurrentEpoch (abstractState m a) = getCurrentEpoch s := by
    apply UInt64.toNat_inj.mp
    rw [epochEq hs,← currentEq he]
    unfold abstractState GetTotalActiveBalance.stateAt getCurrentEpoch
      EthLib.Consensus.computeEpochAtSlot GetTotalActiveBalance.currentEpoch ComputeEpochAtSlot.ref
    simp only [balance]
    cases a.preset <;> rfl
  unfold getTotalActiveBalance EthLib.Consensus.getActiveValidatorIndicesChecked
    EthLib.Consensus.getTotalBalance
  simp only [hs.items,projected he,Array.size_map,Array.toList_map,marked,ep,filtered]
  have same : (toEthLibPreset a.preset).EFFECTIVE_BALANCE_INCREMENT =
      (GetTotalActiveBalance.toEthLibPreset a.preset).EFFECTIVE_BALANCE_INCREMENT := by
    cases a.preset <;> rfl
  rw [same]

end Lantern.Proofs.ProcessSlashings

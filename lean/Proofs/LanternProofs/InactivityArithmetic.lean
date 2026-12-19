import LanternProofs.InactivityMemory

namespace Lantern.Proofs.ProcessInactivityUpdates

open Lantern.Models Lantern.Contract
open Lantern.Reference Lantern.Reference.ProcessInactivityUpdates
open EthLib.Consensus (Validator Config TransitionError AccessorError getCurrentEpoch getPreviousEpoch
  getUnslashedParticipatingIndices getActiveValidatorIndicesChecked getValidator hasFlag
  markIndices isActiveValidator liftArith liftAccessor getEligibleValidatorIndices
  getFinalityDelay isInInactivityLeak nextInactivityScore updateInactivityScore processInactivityUpdates)
open EthLib.Base.Uint64 (toNat_saturatingSub ofNatChecked addChecked subChecked)
open GetEligibleValidatorIndices (item)

set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {m b c : Memory} {a : Args} {s : Pre a} {cfg : Config} {p n i j k : Nat}


open AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.GetIndexForNewBuilder (u64At_lt)

theorem slotShift (a : Args) : addr a.slot.toNat >>> GetIndexForNewBuilder.log2SlotsPerEpoch a.preset =
    addr (current a) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight,addrVal a.slot.toNat_lt,addrVal (currentLt a)]
  unfold current GetEligibleValidatorIndices.current GetEligibleValidatorIndices.shape registry
  cases a.preset <;> rfl

theorem finalLt (lt : a.finalized.toNat < current a) : a.finalized.toNat+5 < 2^64 := by
  have h : current a ≤ (2^64-1) / 8 := by
    have h := a.slot.toNat_lt
    unfold current GetEligibleValidatorIndices.current GetEligibleValidatorIndices.shape registry
    cases a.preset <;> change a.slot.toNat >>> _ ≤ _ <;> rw [Nat.shiftRight_eq_div_pow]
    · change a.slot.toNat / 32 ≤ _
      omega
    · change a.slot.toNat / 8 ≤ _
      omega
  omega

theorem ptrLt (he : Entry m a) : biasPtr a < 2^64 := by
  have := he.configFit
  unfold Fits at this
  unfold biasPtr
  split <;> omega

theorem ptrOk (h : biasPtr a ≠ 0) : biasPtr a = a.config+192 := by
  unfold biasPtr at *
  split
  · rfl
  · rename_i hneg
    rw [ite_eq_right hneg] at h
    exact (h rfl).elim

theorem ptrFail : biasPtr a = 0 ↔ current a ≤ a.finalized.toNat := by
  unfold biasPtr
  split <;> omega

theorem recoveryLt (a : Args) : recovery a < 2^64 := by
  unfold recovery
  split
  · exact a.rate.toNat_lt
  · decide

theorem recoveryOff (h : a.finalized.toNat+5 < current a) : recovery a = 0 := by
  unfold recovery
  rw [ite_eq_right (by omega)]

theorem recoveryOn (h : a.finalized.toNat < current a) (lo : ¬a.finalized.toNat+5 < current a) :
    recovery a = a.rate.toNat := by
  exact ite_eq_left ⟨h,by omega⟩

theorem carry (u v : UInt64) :
    (addr (u.toNat+v.toNat)).toNat < v.toNat ↔ 2^64 ≤ u.toNat+v.toNat := by
  have := u.toNat_lt
  have := v.toNat_lt
  unfold addr
  rw [BitVec.toNat_ofNat]
  omega

theorem maskEq (x : Nat) : addr x &&& 2 = addr (x &&& 2) := by
  change addr x &&& addr 2 = _
  exact BitVec.ofNat_and.symm

theorem maskZero (b : UInt8) : addr (b.toNat &&& 2) = 0#64 ↔ hasFlag b 1 = false := by
  revert b
  decide

theorem rowValues (he : Entry m a) (hi : i < a.validators) :
    u64At m (source a i+104) = activation a i ∧ u64At m (source a i+112) = exitAt a i ∧
    u64At m (source a i+120) = withdraw a i ∧
    (u8At m (source a i+88) ≠ 0 ↔ slashed a i = true) := by
  have eq : IsActiveValidator.validatorAt m (source a i) = item (registry a) i := he.validators.records i hi
  unfold activation exitAt withdraw slashed GetEligibleValidatorIndices.act GetEligibleValidatorIndices.leaveEpoch
    GetEligibleValidatorIndices.withdraw GetEligibleValidatorIndices.slashed
  rw [← eq]
  simp only [IsActiveValidator.validatorAt,UInt64.toNat_ofNat_of_lt' (u64At_lt _ _),decide_eq_true_eq,
    and_self]

theorem sourceNext (a : Args) (i : Nat) : addr (source a i)+128 = addr (source a (i+1)) := by
  unfold source
  rw [Nat.mul_add,Nat.mul_one,← Nat.add_assoc]
  exact (BitVec.ofNat_add _ _).symm

theorem destNext (a : Args) (i : Nat) : addr (dest a i)+8 = addr (dest a (i+1)) := by
  unfold dest
  rw [Nat.mul_add,Nat.mul_one,← Nat.add_assoc]
  exact (BitVec.ofNat_add _ _).symm

theorem flagNext (a : Args) (i : Nat) : addr (atFlag a i)+1 = addr (atFlag a (i+1)) := by
  unfold atFlag
  rw [← Nat.add_assoc]
  exact (BitVec.ofNat_add _ _).symm

theorem subOne {x : Nat} (nz : x ≠ 0) : addr x - 1 = addr (x-1) :=
  addrDiff (by omega : 1 ≤ x)

theorem decLeft (hi : i < a.validators) :
    addr (a.validators-i)-1 = addr (a.validators-(i+1)) := by
  rw [subOne (by omega),Nat.sub_sub]

theorem needEq (a : Args) :
    (a.validators+a.validators+a.validators)*8+1048648 = need a := by unfold need;omega

theorem needEq' (a : Args) :
    (a.validators+a.validators+a.validators)*8+72+1048576 = need a := by unfold need;omega

theorem leftShift (n i : Nat) : addr n <<< i = addr (n*2^i) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.shiftLeft_eq,Nat.mod_mul_mod]

theorem byteEq (m : Memory) (p : Nat) : readLE m p 1 = u8At m p := by
  simp [readLE,u8At]

theorem byteLt (m : Memory) (p : Nat) : u8At m p < 2^64 := by
  have h : u8At m p < 256 := (byteAt m p).toBitVec.isLt
  omega


theorem rowZero (he : Entry m a) (hi : i < a.validators) :
    addr (u8At m (source a i+88)) = 0#64 ↔ slashed a i = false := by
  rw [addrZero (byteLt _ _),← Bool.not_eq_true,← (rowValues he hi).2.2.2]
  omega

theorem rowNonzero (he : Entry m a) (hi : i < a.validators) :
    addr (u8At m (source a i+88)) ≠ 0#64 ↔ slashed a i = true := by
  rw [Ne,rowZero he hi,Bool.not_eq_false]

theorem flagEq (he : Entry m a) (hi : i < a.validators) :
    readLE m (atFlag a i) 1 = (a.flags i).toNat := by
  rw [byteEq]
  unfold u8At
  rw [he.flags i hi]

end Lantern.Proofs.ProcessInactivityUpdates

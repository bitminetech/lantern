import LanternProofs.ConsolidationsQueue

namespace Lantern.Proofs.ProcessPendingConsolidations

open Lantern.Models Lantern.Contract
open Lantern.Reference Lantern.Reference.ProcessPendingConsolidations
open EthLib.Consensus (Validator PendingConsolidation TransitionError AccessorError getCurrentEpoch
  getBalance getValidator decreaseBalance increaseBalance liftArith liftAccessor
  passPendingConsolidations processPendingConsolidations)
open EthLib.Base.Uint64 (toNat_saturatingSub ofNatChecked addChecked subChecked)
open GetEligibleValidatorIndices (item)

set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {m b c : Memory} {a : Args} {s : Pre a} {xs ys : Array UInt64} {err : Nat} {p n i j k : Nat}


open AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.GetIndexForNewBuilder (u64At_lt)

theorem slotShift (a : Args) : addr a.slot.toNat >>> GetIndexForNewBuilder.log2SlotsPerEpoch a.mode.preset =
    addr (current a) := by
  rw [modePreset]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight,addrVal a.slot.toNat_lt,addrVal (currentLt a)]
  unfold current GetEligibleValidatorIndices.current GetEligibleValidatorIndices.shape registry
  cases a.preset <;> rfl

theorem remainingLt (he : Entry m a) (i : Nat) : a.count-i < 2^64 :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) (countLt he)

theorem carry (a : Args) (i : Nat) (xs : Array UInt64) :
    (addr (credit a i xs)).toNat < (addr (moved a i xs)).toNat ↔ 2^64 ≤ credit a i xs := by
  have := balLt xs (dst a i)
  have := movedLt a i xs
  rw [addrVal (movedLt ..),credit,BitVec.toNat_ofNat]
  omega

theorem rows (he : Entry m a) (hi : i < a.count) :
    u64At m (record a (src a i)+80) = effective a i ∧
    u64At m (record a (src a i)+120) = withdraw a i ∧
    (u8At m (record a (src a i)+88) ≠ 0 ↔ slashed a i = true) := by
  have eq : IsActiveValidator.validatorAt m (record a (src a i)) = item (registry a) (src a i) :=
    he.validators.records _ (he.indices i hi).1
  unfold effective withdraw slashed
  rw [← eq]
  simp only [IsActiveValidator.validatorAt,UInt64.toNat_ofNat_of_lt' (u64At_lt _ _),decide_eq_true_eq,and_self]

theorem readOffset (he : Entry m a) : u64At m (field a) = a.offset := by
  unfold field validatorsOffset
  rw [modePreset]
  exact he.validators.offsetEq

theorem ticketNext (a : Args) (i : Nat) : addr (ticket a i)+16 = addr (ticket a (i+1)) := by
  unfold ticket
  rw [Nat.mul_add,Nat.mul_one,← Nat.add_assoc]
  exact (BitVec.ofNat_add _ _).symm

theorem decLeft (hi : i < a.count) :
    addr (a.count-i)-1 = addr (a.count-(i+1)) := by
  exact addrDiff (by omega : 1 ≤ a.count-i)

theorem countWord (he : Entry m a) (i : Nat) : addr (a.count-i) = addr a.count ↔ a.count-i = a.count := by
  rw [← BitVec.toNat_inj,addrVal (remainingLt he _),addrVal (countLt he)]

theorem leftShift (n i : Nat) : addr n <<< i = addr (n*2^i) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.shiftLeft_eq,Nat.mod_mul_mod]

theorem byteEq (m : Memory) (p : Nat) : readLE m p 1 = u8At m p := by
  simp [readLE,u8At]

theorem byteLt (m : Memory) (p : Nat) : u8At m p < 2^64 := by
  have h : u8At m p < 256 := (byteAt m p).toBitVec.isLt
  omega



theorem rowNonzero (he : Entry m a) (hi : i < a.count) :
    addr (u8At m (record a (src a i)+88)) ≠ 0#64 ↔ slashed a i = true := by
  rw [Ne,addrZero (byteLt _ _)]
  exact (rows he hi).2.2
theorem sameAddr {p q : Nat} (hp : p < 2^64) (hq : q < 2^64) : addr p = addr q ↔ p = q := by
  rw [← BitVec.toNat_inj,addrVal hp,addrVal hq]

theorem wordEq {p q : Nat} (hp : p < 2^64) (hq : q < 2^64) :
    (addr p - addr q == 0) = true ↔ p = q := by
  rw [beq_iff_eq,← sameAddr hp hq]
  bv_omega

end Lantern.Proofs.ProcessPendingConsolidations

import LanternProofs.StorePrune.Access

namespace Lantern.Reference.StorePrune
open Lantern.Models
open Lantern.Reference.GetCommitteeCountPerSlot (Before Stored sameRead)
open Lantern.Reference.GetCurrentStoreEpoch (u64At_lt)
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {m b c d : Memory} {a : Args} {i j k f p n x : Nat} {q : Address}
theorem maskRoom (he : Entry m a) :
    addr a.room &&& 0xfffffffffffffff8 = addr (boundary a) := by
  change addr a.room &&& (BitVec.allOnes 64 <<< (3 : Nat)) = _
  rw [← BitVec.shiftLeft_ushiftRight]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft,BitVec.toNat_ushiftRight,asNat (counts he).2.2.2,
    Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq]
  rfl

theorem tableOffset (he : Entry m a) (ok : required a ≤ a.room) :
    addr a.scratch + (addr (boundary a) - addr (8*a.blocks)) = addr (table a) := by
  have cap := (counts he).2.2.2
  have eq := (tableBounds he ok).2.2.2.2
  unfold required at ok
  rw [BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) (by unfold boundary;omega),eq]
  exact (BitVec.ofNat_add ..).symm

theorem tableSum (he : Entry m a) (ok : required a ≤ a.room) :
    addr a.scratch + addr (boundary a) - addr (8*a.blocks) = addr (table a) := by
  rw [← tableOffset he ok,BitVec.sub_eq_add_neg,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem addAddr (i j : Nat) : addr i + addr j = addr (i+j) := (BitVec.ofNat_add ..).symm

end Lantern.Reference.StorePrune

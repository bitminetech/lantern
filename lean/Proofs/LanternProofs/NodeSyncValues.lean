import LanternReference.NodeSyncValues
import LanternReference.EpochReset
import LanternReference.GetMaxPayloadGasLimit

namespace Lantern.Proofs.NodeSyncValues

open Lantern.Models Lantern.Contract Lantern.Reference Lantern.Reference.NodeSyncValues

theorem inc_lt (a : Args) : increments a < 2^64 :=
  Nat.lt_of_le_of_lt (Nat.div_le_self _ _) a.total.toNat_lt

theorem base_lt {m : Memory} {a : Args} (h : Entry m a) : base a < 2^64 := by
  have := base_bound h.bound
  omega

theorem part_lt {m : Memory} {a : Args} (h : Entry m a) : participant a < 2^64 :=
  Nat.lt_of_le_of_lt (participant_le a) (base_lt h)

theorem prop_lt {m : Memory} {a : Args} (h : Entry m a) : proposer a < 2^64 :=
  Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (part_lt h)

theorem accepted {m f : Memory} {a : Args} (h : Entry m a)
    (first : u64At f a.out = participant a) (second : u64At f (a.out+8) = proposer a)
    (outside : ∀ q, ¬Writable a q → f q = m q) : Post m a 0 f := by
  obtain ⟨x,y⟩ := rewards a h.bound
  refine ⟨⟨rfl,_,_,x,y,?_⟩,outside⟩
  rw [UInt64.toNat_ofNat_of_lt' (part_lt h),UInt64.toNat_ofNat_of_lt' (prop_lt h)]
  exact ⟨⟨part_lt h,first⟩,prop_lt h,second⟩

theorem written {m g f : Memory} {a : Args} (h : Entry m a)
    (x : EpochReset.Write m a.out (participant a) g)
    (y : EpochReset.Write g (a.out+8) (proposer a) f) : Post m a 0 f := by
  refine accepted h (Eq.trans ?_ x.holds.2) y.holds.2 ?_
  · apply GetMaxPayloadGasLimit.u64At_congr
    intro i hi
    apply y.frame
    have := h.outFit
    unfold Fits at this
    unfold Within
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : a.out+i < 2^64)]
    omega
  · intro q nq
    unfold Writable Within at nq
    exact (y.frame q (by unfold Within;omega)).trans (x.frame q (by unfold Within;omega))

theorem shifted {m : Memory} {a : Args} (h : Entry m a) :
    addr (base a) >>> shift a.preset = addr (participant a) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (base_lt h),
      BitVec.toNat_ofNat,Nat.mod_eq_of_lt (part_lt h),Nat.shiftRight_eq_div_pow]
  rfl

end Lantern.Proofs.NodeSyncValues

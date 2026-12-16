import LanternProofs.ARM64.DbDiffer.Merge

namespace Lantern.ARM64.DbDiffer

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.DbDiffer
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep conditionZero conditionLo retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

open Lantern.Proofs.ARM64.lantern_node_size (lsl lsr lslStep lsrStep)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6144

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State}

def roundLog (e : Env) (a : Args) (i : Nat) (log : List Event) :=
  quiet e 14 :: byteLog e 15 (a.state + i) :: quiet e 16 :: quiet e 17 ::
  (if i < a.common then quiet e 18 :: byteLog e 19 (a.base + i) :: quiet e 20 :: (mergeLog e a i log) else (mergeLog e a i log))

theorem round (he : Entry m a) (ha : admitted e m a) (i : Nat) (hi : i < a.stop) (v : BitVec 64)
    (h : Ready e a 14 s)
    (state : get s 1 = addr a.state)
    (base : get s 0 = addr a.base)
    (common : get s 9 = addr a.common)
    (size : get s 10 = addr a.size)
    (ix : get s 11 = addr (i))
    (lim : get s 12 = addr (a.start+8))
    (acc : get s 13 = v)
    (log : List Event)
    (next : ∀ t, Ready e a (if i+1 < a.stop then 14 else 27) t →
      get t 1 = addr a.state →
      get t 0 = addr a.base →
      get t 9 = addr a.common →
      get t 10 = addr a.size →
      get t 11 = addr (i+1) →
      get t 12 = addr (a.start+8) →
      get t 13 = v ||| delta m a i →
      Runs e m a t (ref m a) log) :
    Runs e m a s (ref m a) (roundLog e a i log) := by
  have bounds := he.bounds
  refine putStep ha h (regOp .ADD (r 14) (r 1) (r 11)) (by decide) rfl rfl rfl 14 (by decide) (by decide)
    (addr (a.state + i)) (quiet e 14) ?_ (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩) _ ?_
  · rw [addRegStep,show get s 1 = _ from state,show get s 11 = _ from ix,← BitVec.ofNat_add]
  intro s1 h1 val1 keep1
  have ptr1 : get s1 14 + 0#64 = addr (a.state + i) := by
    rw [show get s1 14 = _ from val1,BitVec.add_zero]
  refine putStep ha h1 (octet 14 14) (by decide) rfl rfl rfl 14 (by decide) (by decide)
    ((m (addr (a.state + i))).zeroExtend 64) (byteLog e 15 (a.state + i)) ?_ (Event.mk.injEq .. |>.mpr ⟨h1.pc,h1.sp,congrArg (fun q => [DataAccess.mk false q 1]) ptr1,rfl⟩) _ ?_
  · have can : s1.mem.canRead (get s1 14) 1 = true := by
      rw [h1.mem,show get s1 14 = _ from val1]
      exact ha.2.readPerm _ (.inl (.inr (byteWithin he.stateFit (by omega))))
    rw [loadOctet _ _ _ _ can,h1.mem,show get s1 14 = _ from val1,ha.2.memory]
  intro s2 h2 val2 keep2
  by_cases inBase : i < a.common
  · simp only [inBase,ite_true,ite_false,dite_true,dite_false]
    refine cmpBranch ha h2 11 9 (by decide) rfl (.bCond .CS (16)) (16) 21 (18)
      rfl ?_ rfl _ ?_
    · right
      refine ⟨rfl,?_⟩
      rw [show get s2 11 = _ from ((keep2 11 (by decide)).trans ((keep1 11 (by decide)).trans ix)),show get s2 9 = _ from ((keep2 9 (by decide)).trans ((keep1 9 (by decide)).trans common)),BitVec.toNat_ofNat,BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : i < 2^64),Nat.mod_eq_of_lt (by omega : a.common < 2^64)] <;>
        split <;> first | rfl | omega
    intro s3 h3 same3
    refine putStep ha h3 (regOp .ADD (r 15) (r 0) (r 11)) (by decide) rfl rfl rfl 15 (by decide) (by decide)
      (addr (a.base + i)) (quiet e 18) ?_ (Event.mk.injEq .. |>.mpr ⟨h3.pc,h3.sp,rfl,rfl⟩) _ ?_
    · rw [addRegStep,show get s3 0 = _ from ((same3 0).trans ((keep2 0 (by decide)).trans ((keep1 0 (by decide)).trans base))),show get s3 11 = _ from ((same3 11).trans ((keep2 11 (by decide)).trans ((keep1 11 (by decide)).trans ix))),← BitVec.ofNat_add]
    intro s4 h4 val4 keep4
    have ptr4 : get s4 15 + 0#64 = addr (a.base + i) := by
      rw [show get s4 15 = _ from val4,BitVec.add_zero]
    refine putStep ha h4 (octet 15 15) (by decide) rfl rfl rfl 15 (by decide) (by decide)
      ((m (addr (a.base + i))).zeroExtend 64) (byteLog e 19 (a.base + i)) ?_ (Event.mk.injEq .. |>.mpr ⟨h4.pc,h4.sp,congrArg (fun q => [DataAccess.mk false q 1]) ptr4,rfl⟩) _ ?_
    · have can : s4.mem.canRead (get s4 15) 1 = true := by
        rw [h4.mem,show get s4 15 = _ from val4]
        exact ha.2.readPerm _ (.inl (.inl (byteWithin he.baseFit (by omega))))
      rw [loadOctet _ _ _ _ can,h4.mem,show get s4 15 = _ from val4,ha.2.memory]
    intro s5 h5 val5 keep5
    refine putStep ha h5 (eor 14 15) (by decide) rfl rfl rfl 14 (by decide) (by decide)
      (delta m a i) (quiet e 20) ?_ (Event.mk.injEq .. |>.mpr ⟨h5.pc,h5.sp,rfl,rfl⟩) _ ?_
    · rw [xorStep,show get s5 14 = _ from ((keep5 14 (by decide)).trans ((keep4 14 (by decide)).trans ((same3 14).trans val2))),show get s5 15 = _ from val5,delta,ite_eq_left inBase]
    intro s6 h6 val6 keep6
    exact merge he ha i hi v h6
      ((keep6 1 (by decide)).trans ((keep5 1 (by decide)).trans ((keep4 1 (by decide)).trans ((same3 1).trans ((keep2 1 (by decide)).trans ((keep1 1 (by decide)).trans state))))))
      ((keep6 0 (by decide)).trans ((keep5 0 (by decide)).trans ((keep4 0 (by decide)).trans ((same3 0).trans ((keep2 0 (by decide)).trans ((keep1 0 (by decide)).trans base))))))
      ((keep6 9 (by decide)).trans ((keep5 9 (by decide)).trans ((keep4 9 (by decide)).trans ((same3 9).trans ((keep2 9 (by decide)).trans ((keep1 9 (by decide)).trans common))))))
      ((keep6 10 (by decide)).trans ((keep5 10 (by decide)).trans ((keep4 10 (by decide)).trans ((same3 10).trans ((keep2 10 (by decide)).trans ((keep1 10 (by decide)).trans size))))))
      ((keep6 11 (by decide)).trans ((keep5 11 (by decide)).trans ((keep4 11 (by decide)).trans ((same3 11).trans ((keep2 11 (by decide)).trans ((keep1 11 (by decide)).trans ix))))))
      ((keep6 12 (by decide)).trans ((keep5 12 (by decide)).trans ((keep4 12 (by decide)).trans ((same3 12).trans ((keep2 12 (by decide)).trans ((keep1 12 (by decide)).trans lim))))))
      ((keep6 13 (by decide)).trans ((keep5 13 (by decide)).trans ((keep4 13 (by decide)).trans ((same3 13).trans ((keep2 13 (by decide)).trans ((keep1 13 (by decide)).trans acc))))))
      val6 log next
  · simp only [inBase,ite_true,ite_false,dite_true,dite_false]
    refine cmpBranch ha h2 11 9 (by decide) rfl (.bCond .CS (16)) (16) 21 (21)
      rfl ?_ rfl _ ?_
    · right
      refine ⟨rfl,?_⟩
      rw [show get s2 11 = _ from ((keep2 11 (by decide)).trans ((keep1 11 (by decide)).trans ix)),show get s2 9 = _ from ((keep2 9 (by decide)).trans ((keep1 9 (by decide)).trans common)),BitVec.toNat_ofNat,BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : i < 2^64),Nat.mod_eq_of_lt (by omega : a.common < 2^64)] <;>
        split <;> first | rfl | omega
    intro s3 h3 same3
    have padded : get s3 14 = delta m a i := by
      rw [show get s3 14 = _ from ((same3 14).trans val2),delta,ite_eq_right inBase]
      exact BitVec.xor_zero.symm
    exact merge he ha i hi v h3
      ((same3 1).trans ((keep2 1 (by decide)).trans ((keep1 1 (by decide)).trans state)))
      ((same3 0).trans ((keep2 0 (by decide)).trans ((keep1 0 (by decide)).trans base)))
      ((same3 9).trans ((keep2 9 (by decide)).trans ((keep1 9 (by decide)).trans common)))
      ((same3 10).trans ((keep2 10 (by decide)).trans ((keep1 10 (by decide)).trans size)))
      ((same3 11).trans ((keep2 11 (by decide)).trans ((keep1 11 (by decide)).trans ix)))
      ((same3 12).trans ((keep2 12 (by decide)).trans ((keep1 12 (by decide)).trans lim)))
      ((same3 13).trans ((keep2 13 (by decide)).trans ((keep1 13 (by decide)).trans acc)))
      padded log next

end Lantern.ARM64.DbDiffer

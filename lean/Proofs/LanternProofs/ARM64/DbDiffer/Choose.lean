import LanternProofs.ARM64.DbDiffer.Loop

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

def chooseLog (e : Env) (a : Args) :=
  quiet e 5 :: quiet e 6 ::
  (if a.common < a.start+8 then quiet e 13 :: scan e a a.start (a.stop-a.start) else fastLog e a)

theorem choose (he : Entry m a) (ha : admitted e m a)
    (h : Ready e a 5 s)
    (state : get s 1 = addr a.state)
    (base : get s 0 = addr a.base)
    (common : get s 9 = addr a.common)
    (size : get s 10 = addr a.size)
    (ix : get s 11 = addr (a.start))
    (lim : get s 12 = addr (a.start+8)) :
    Runs e m a s (ref m a) (chooseLog e a) := by
  have bounds := he.bounds
  unfold chooseLog
  by_cases short : a.common < a.start+8
  · simp only [short,ite_true,ite_false]
    refine cmpBranch ha h 9 12 (by decide) rfl (.bCond .CC (28)) (28) 13 (13)
      rfl ?_ rfl _ ?_
    · left
      refine ⟨rfl,?_⟩
      rw [show get s 9 = _ from common,show get s 12 = _ from lim,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : a.common < 2^64),Nat.mod_eq_of_lt (by omega : a.start+8 < 2^64)] <;>
        split <;> first | rfl | omega
    intro s1 h1 same1
    refine putStep ha h1 (movZ 13 0) (by decide) rfl rfl rfl 13 (by decide) (by decide)
      (0) (quiet e 13) ?_ (Event.mk.injEq .. |>.mpr ⟨h1.pc,h1.sp,rfl,rfl⟩) _ ?_
    · exact movZStep _ _ _ _
    intro s2 h2 val2 keep2
    exact loop he ha (a.stop-a.start) a.start (by omega) 0 (startGood he)
      (by rw [ite_eq_left bounds.1];exact h2)
      ((keep2 1 (by decide)).trans ((same1 1).trans state))
      ((keep2 0 (by decide)).trans ((same1 0).trans base))
      ((keep2 9 (by decide)).trans ((same1 9).trans common))
      ((keep2 10 (by decide)).trans ((same1 10).trans size))
      ((keep2 11 (by decide)).trans ((same1 11).trans ix))
      ((keep2 12 (by decide)).trans ((same1 12).trans lim))
      val2
  · simp only [short,ite_true,ite_false]
    refine cmpBranch ha h 9 12 (by decide) rfl (.bCond .CC (28)) (28) 13 (7)
      rfl ?_ rfl _ ?_
    · left
      refine ⟨rfl,?_⟩
      rw [show get s 9 = _ from common,show get s 12 = _ from lim,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : a.common < 2^64),Nat.mod_eq_of_lt (by omega : a.start+8 < 2^64)] <;>
        split <;> first | rfl | omega
    intro s1 h1 same1
    exact fast he ha (by omega) h1 ((same1 11).trans ix) ((same1 0).trans base) ((same1 1).trans state)

end Lantern.ARM64.DbDiffer

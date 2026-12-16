import LanternProofs.ARM64.NodeDbEnvelope.Ops

namespace Lantern.ARM64.NodeDbEnvelope

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.NodeDbEnvelope
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep conditionZero conditionLo retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

open Lantern.Proofs.ARM64.lantern_node_size (lsl lsr lslStep lsrStep multiply lowStep)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6144

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State} {i : Nat}


theorem minusNat (x y : Nat) (h : y ≤ x) : addr x - addr y = addr (x-y) := by
  have eq := congrArg addr (Nat.sub_add_cancel h)
  unfold addr at eq
  rw [BitVec.ofNat_add] at eq
  exact (congrArg (fun z => z - addr y) eq.symm).trans (BitVec.add_sub_cancel _ _)
theorem minusOne (p : Program) (s : State) (d : Nat) :
    p.evalInst (immOp .SUB d d 1) s = (put s d (get s d - 1)).advancePC := by
  simp [Program.evalInst,execInstWithSvc,evalAddSub,State.readReg,State.writeReg,subResult]
  rw [show 18446744073709551614#64 = ~~~(1#64) from rfl,subResult]


def tagLog (e : Env) (a : Args) :=
  quiet e 16 :: quiet e 17 :: quiet e 18 :: quiet e 19 :: quiet e 20 :: quiet e 21 :: quiet e 22 :: finishLog e a

theorem encode (he : Entry m a) (ha : admitted e m a)
    (h : Ready e a 16 s)
    (queryVal : get s 10 = addr a.slot) (wordVal : get s 9 = addr a.value)
    (live : a.live) (nz : a.value ≠ 0) :
    Runs e m a s (ref m a) (tagLog e a) := by
  refine putStep ha h (immOp .SUB 9 9 1) (by decide) rfl rfl rfl 9 (by decide) (by decide)
    (addr (a.value-1)) (quiet e 16) ?_ (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩) _ ?_
  · rw [minusOne,show get s 9 = _ from wordVal];exact congrArg (fun z => (put s 9 z).advancePC) (minusNat _ 1 (by omega))
  intro s1 h1 val1 keep1
  refine putStep ha h1 (lsr 10 10 13) (by decide) rfl rfl rfl 10 (by decide) (by decide)
    (addr a.slot >>> 13) (quiet e 17) ?_ (Event.mk.injEq .. |>.mpr ⟨h1.pc,h1.sp,rfl,rfl⟩) _ ?_
  · rw [lsrStep _ _ _ _ _ (by decide)]
    change (put s1 10 (get s1 10 >>> 13)).advancePC = _
    rw [show get s1 10 = _ from ((keep1 10 (by decide)).trans queryVal)]
  intro s2 h2 val2 keep2
  refine putStep ha h2 (lsl 10 10 44) (by decide) rfl rfl rfl 10 (by decide) (by decide)
    ((addr a.slot >>> 13) <<< 44) (quiet e 18) ?_ (Event.mk.injEq .. |>.mpr ⟨h2.pc,h2.sp,rfl,rfl⟩) _ ?_
  · rw [lslStep _ _ _ _ _ (by decide) (by decide)]
    change (put s2 10 (get s2 10 <<< 44)).advancePC = _
    rw [show get s2 10 = _ from val2]
  intro s3 h3 val3 keep3
  refine putStep ha h3 (combine 10) (by decide) rfl rfl rfl 9 (by decide) (by decide)
    (addr (a.value-1) ||| ((addr a.slot >>> 13) <<< 44)) (quiet e 19) ?_ (Event.mk.injEq .. |>.mpr ⟨h3.pc,h3.sp,rfl,rfl⟩) _ ?_
  · rw [orStep,show get s3 9 = _ from ((keep3 9 (by decide)).trans ((keep2 9 (by decide)).trans val1)),show get s3 10 = _ from val3]
  intro s4 h4 val4 keep4
  refine putStep ha h4 (movZ 11 1) (by decide) rfl rfl rfl 11 (by decide) (by decide)
    (1) (quiet e 20) ?_ (Event.mk.injEq .. |>.mpr ⟨h4.pc,h4.sp,rfl,rfl⟩) _ ?_
  · rw [movZStep];rfl
  intro s5 h5 val5 keep5
  refine putStep ha h5 (lsl 11 11 63) (by decide) rfl rfl rfl 11 (by decide) (by decide)
    (((1 : BitVec 64) <<< 63)) (quiet e 21) ?_ (Event.mk.injEq .. |>.mpr ⟨h5.pc,h5.sp,rfl,rfl⟩) _ ?_
  · rw [lslStep _ _ _ _ _ (by decide) (by decide)]
    change (put s5 11 (get s5 11 <<< 63)).advancePC = _
    rw [show get s5 11 = _ from val5]
  intro s6 h6 val6 keep6
  refine putStep ha h6 (combine 11) (by decide) rfl rfl rfl 9 (by decide) (by decide)
    (addr (a.value-1) ||| ((addr a.slot >>> 13) <<< 44) ||| ((1 : BitVec 64) <<< 63)) (quiet e 22) ?_ (Event.mk.injEq .. |>.mpr ⟨h6.pc,h6.sp,rfl,rfl⟩) _ ?_
  · rw [orStep,show get s6 9 = _ from ((keep6 9 (by decide)).trans ((keep5 9 (by decide)).trans val4)),show get s6 11 = _ from val6]
  intro s7 h7 val7 keep7
  refine finish he ha _ h7 _ (refBound m a) (val7.trans ?_)
  rw [reference he,ite_eq_right (Nat.not_lt.mpr live.1),ite_eq_right (Nat.not_le.mpr live.2),recordId,ite_eq_right nz]
  unfold addr;rw [BitVec.ofNat_toNat,BitVec.setWidth_eq] <;> rfl

end Lantern.ARM64.NodeDbEnvelope

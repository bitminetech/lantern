import LanternProofs.ARM64.NodeDbEnvelope.Word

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


def rowLog (e : Env) (a : Args) :=
  quiet e 8 :: quiet e 9 :: quiet e 10 :: readLog e 11 (a.table+24) :: quiet e 12 :: quiet e 13 :: readLog e 14 (a.row+96) :: wordLog e a

theorem readRow (he : Entry m a) (ha : admitted e m a)
    (h : Ready e a 8 s)
    (tab : get s 0 = addr a.table)
    (queryVal : get s 10 = addr a.slot) (firstVal : get s 11 = addr a.first)
    (live : a.live) : Runs e m a s (ref m a) (rowLog e a) := by
  have header := he.header
  obtain ⟨room,aligned,_⟩ := he.inside live
  refine putStep ha h (regOp .SUB (r 12) (r 10) (r 11)) (by decide) rfl rfl rfl 12 (by decide) (by decide)
    (addr (a.slot-a.first)) (quiet e 8) ?_ (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩) _ ?_
  · rw [subRegStep,queryVal,firstVal,minusNat _ _ live.1]
  intro s1 h1 val1 keep1
  refine putStep ha h1 (movZ 13 104) (by decide) rfl rfl rfl 13 (by decide) (by decide)
    (104) (quiet e 9) ?_ (Event.mk.injEq .. |>.mpr ⟨h1.pc,h1.sp,rfl,rfl⟩) _ ?_
  · rw [movZStep];rfl
  intro s2 h2 val2 keep2
  refine putStep ha h2 (multiply 12 12 13) (by decide) rfl rfl rfl 12 (by decide) (by decide)
    (addr ((a.slot-a.first)*104)) (quiet e 10) ?_ (Event.mk.injEq .. |>.mpr ⟨h2.pc,h2.sp,rfl,rfl⟩) _ ?_
  · rw [lowStep]
    change (put s2 12 (get s2 12 * get s2 13)).advancePC = _
    rw [show get s2 12 = _ from ((keep2 12 (by decide)).trans val1),show get s2 13 = _ from val2];unfold addr;rw [BitVec.ofNat_mul];rfl
  intro s3 h3 val3 keep3
  have fits11 : Fits (a.table+24) 8 := by have hf := he.tableFit;unfold Fits at hf ⊢;omega
  have ptr3 : get s3 0 + 24#64 = addr (a.table+24) := by
    rw [show get s3 0 = _ from ((keep3 0 (by decide)).trans ((keep2 0 (by decide)).trans ((keep1 0 (by decide)).trans tab))),← show addr 24 = 24#64 from rfl,← BitVec.ofNat_add]
  refine putStep ha h3 (field 11 0 24) (by decide) rfl rfl rfl 11 (by decide) (by decide)
    (addr a.slots) (readLog e 11 (a.table+24)) ?_ (Event.mk.injEq .. |>.mpr ⟨h3.pc,h3.sp,congrArg (fun q => [DataAccess.mk false q 8]) ptr3,rfl⟩) _ ?_
  · have read := readStep ha h3 11 _ _ _ ptr3 fits11 (fun q hq => .inl (by unfold Within at hq ⊢;omega));rw [he.slotsEq] at read;exact read
  intro s4 h4 val4 keep4
  refine putStep ha h4 (regOp .ADD (r 11) (r 0) (r 11)) (by decide) rfl rfl rfl 11 (by decide) (by decide)
    (addr (a.table+a.slots)) (quiet e 12) ?_ (Event.mk.injEq .. |>.mpr ⟨h4.pc,h4.sp,rfl,rfl⟩) _ ?_
  · rw [addRegStep,show get s4 0 = _ from ((keep4 0 (by decide)).trans ((keep3 0 (by decide)).trans ((keep2 0 (by decide)).trans ((keep1 0 (by decide)).trans tab)))),show get s4 11 = _ from val4,← BitVec.ofNat_add]
  intro s5 h5 val5 keep5
  refine putStep ha h5 (regOp .ADD (r 11) (r 11) (r 12)) (by decide) rfl rfl rfl 11 (by decide) (by decide)
    (addr a.row) (quiet e 13) ?_ (Event.mk.injEq .. |>.mpr ⟨h5.pc,h5.sp,rfl,rfl⟩) _ ?_
  · rw [addRegStep,show get s5 11 = _ from val5,show get s5 12 = _ from ((keep5 12 (by decide)).trans ((keep4 12 (by decide)).trans val3)),← BitVec.ofNat_add,Nat.add_assoc];rfl
  intro s6 h6 val6 keep6
  have fits14 : Fits (a.row+96) 8 := by have hf := he.tableFit;unfold Fits at hf ⊢;unfold Args.row;omega
  have ptr6 : get s6 11 + 96#64 = addr (a.row+96) := by
    rw [show get s6 11 = _ from val6,← show addr 96 = 96#64 from rfl,← BitVec.ofNat_add]
  refine putStep ha h6 (field 9 11 96) (by decide) rfl rfl rfl 9 (by decide) (by decide)
    (addr a.value) (readLog e 14 (a.row+96)) ?_ (Event.mk.injEq .. |>.mpr ⟨h6.pc,h6.sp,congrArg (fun q => [DataAccess.mk false q 8]) ptr6,rfl⟩) _ ?_
  · have read := readStep ha h6 9 _ _ _ ptr6 fits14 (fun q hq => .inl (by unfold Within at hq ⊢;unfold Args.row at hq;omega));rw [he.valueEq live] at read;exact read
  intro s7 h7 val7 keep7
  exact selectWord he ha h7 ((keep7 10 (by decide)).trans ((keep6 10 (by decide)).trans ((keep5 10 (by decide)).trans ((keep4 10 (by decide)).trans ((keep3 10 (by decide)).trans ((keep2 10 (by decide)).trans ((keep1 10 (by decide)).trans queryVal))))))) val7 live

end Lantern.ARM64.NodeDbEnvelope

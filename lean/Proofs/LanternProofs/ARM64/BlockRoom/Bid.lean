import LanternProofs.BlockRoom.Backend
import LanternProofs.ARM64.BlockRoom.Frame

namespace Lantern.ARM64.BlockRoom

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.BlockRoom
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 16000000
set_option maxRecDepth 16000

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p h pos n x y : Nat}

private theorem memPC (s : State) (v : BitVec 64) : (s.setPC v).mem = s.mem := rfl

theorem blockBid (ha : admitted e m a) (he : Entry m a) :
    ∀ {s}, a.fork = .gloas → (backend e m a).bid s →
    ∃ t, (if a.bidSize ≤ a.space 104 then (backend e m a).payload t else (backend e m a).failed t) ∧ (backend e m a).segment s t (ticksBid a .arm64) := by
  intro s hb hs
  let s676 := s
  obtain ⟨h676,arg0,arg1,arg2,mem⟩ := hs
  have vb := he.parent hb
  obtain ⟨s680,h680,p676,v676,k676,m676⟩ := readAt ha he h676 (by decide) 3 5 120 (by decide) rfl
    (he.tableWord 120 (by decide) (by decide)) (by rw [arg2];exact addrPlus _ 120) (a.field 120) (he.layout 120 (by decide) (by decide))
  obtain ⟨s684,h684,p680,v680,k680,m680⟩ := register ha h680 (by decide) (show (ops e a)[170]! = regOp .ADD (r 3) (r 3) (r 1) from rfl) rfl rfl
    3 (by decide) (addr (a.body+a.field 120)) (by rw [addRegStep,v676,((k676 1 (by decide) (by decide)).trans arg1),BitVec.add_comm,addrPlus] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h680.pc,h680.sp,rfl,rfl⟩)
  obtain ⟨s688,h688,p684,v684,k684,m684⟩ := readAt ha he h684 (by decide) 3 3 0 (by decide) rfl
    (he.bodyWord (p:=a.body+a.field 120) (by omega) (by have := vb.field;omega) (by have := he.bodyAligned;have := vb.aligned;omega)) (by rw [v680];exact BitVec.add_zero _) (a.bidOffset) (vb.offset)
  obtain ⟨s692,h692,p688,v688,k688,m688⟩ := register ha h688 (by decide) (show (ops e a)[172]! = regOp .ADD (r 3) (r 3) (r 1) from rfl) rfl rfl
    3 (by decide) (addr (a.signed)) (by rw [addRegStep,v684,((k684 1 (by decide) (by decide)).trans ((k680 1 (by decide) (by decide)).trans ((k676 1 (by decide) (by decide)).trans arg1))),BitVec.add_comm,addrPlus] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h688.pc,h688.sp,rfl,rfl⟩)
  obtain ⟨s696,h696,p692,v692,k692,m692⟩ := readAt ha he h692 (by decide) 4 3 8 (by decide) rfl
    (he.bodyWord (p:=a.signed+8) (by unfold Args.signed;omega) (by have := vb.signedFit;unfold Args.signed;omega) (by have := he.bodyAligned;have := vb.signedAligned;unfold Args.signed;omega)) (by rw [v688];exact addrPlus _ 8) (a.messageOffset) (vb.message)
  obtain ⟨s700,h700,p696,v696,k696,m696⟩ := register ha h696 (by decide) (show (ops e a)[174]! = regOp .ADD (r 3) (r 3) (r 4) from rfl) rfl rfl
    3 (by decide) (addr (a.message)) (by rw [addRegStep,((k692 3 (by decide) (by decide)).trans v688),v692,addrPlus] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h696.pc,h696.sp,rfl,rfl⟩)
  obtain ⟨s704,h704,p700,v700,k700,m700⟩ := readAt ha he h700 (by decide) 3 3 0 (by decide) rfl
    (he.bodyWord (p:=a.message) (by unfold Args.message Args.signed;omega) (by have := vb.messageFit;unfold Args.message Args.signed;omega) (by have := he.bodyAligned;have := vb.signedAligned;have := vb.messageAligned;unfold Args.message Args.signed;omega)) (by rw [v696];exact BitVec.add_zero _) (a.bidSize) (vb.size)
  obtain ⟨s708,h708,p704,v704,k704,m704⟩ := readAt ha he h704 (by decide) 4 5 104 (by decide) rfl
    (he.tableWord 104 (by decide) (by decide)) (by rw [((k700 5 (by decide) (by decide)).trans ((k696 5 (by decide) (by decide)).trans ((k692 5 (by decide) (by decide)).trans ((k688 5 (by decide) (by decide)).trans ((k684 5 (by decide) (by decide)).trans ((k680 5 (by decide) (by decide)).trans ((k676 5 (by decide) (by decide)).trans arg2)))))))];exact addrPlus _ 104) (a.field 104) (he.layout 104 (by decide) (by decide))
  obtain ⟨s712,h712,p708,v708,k708,m708⟩ := register ha h708 (by decide) (show (ops e a)[177]! = regOp .ADD (r 4) (r 4) (r 0) from rfl) rfl rfl
    4 (by decide) (addr (a.slot 104)) (by rw [addRegStep,v704,((k704 0 (by decide) (by decide)).trans ((k700 0 (by decide) (by decide)).trans ((k696 0 (by decide) (by decide)).trans ((k692 0 (by decide) (by decide)).trans ((k688 0 (by decide) (by decide)).trans ((k684 0 (by decide) (by decide)).trans ((k680 0 (by decide) (by decide)).trans ((k676 0 (by decide) (by decide)).trans arg0)))))))),BitVec.add_comm,addrPlus] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h708.pc,h708.sp,rfl,rfl⟩)
  obtain ⟨s716,h716,p712,v712,k712,m712⟩ := readAt ha he h712 (by decide) 6 5 112 (by decide) rfl
    (he.tableWord 112 (by decide) (by decide)) (by rw [((k708 5 (by decide) (by decide)).trans ((k704 5 (by decide) (by decide)).trans ((k700 5 (by decide) (by decide)).trans ((k696 5 (by decide) (by decide)).trans ((k692 5 (by decide) (by decide)).trans ((k688 5 (by decide) (by decide)).trans ((k684 5 (by decide) (by decide)).trans ((k680 5 (by decide) (by decide)).trans ((k676 5 (by decide) (by decide)).trans arg2)))))))))];exact addrPlus _ 112) (a.field 112) (he.layout 112 (by decide) (by decide))
  obtain ⟨s720,h720,p716,v716,k716,m716⟩ := register ha h716 (by decide) (show (ops e a)[179]! = regOp .ADD (r 6) (r 6) (r 0) from rfl) rfl rfl
    6 (by decide) (addr (a.slot 112)) (by rw [addRegStep,v712,((k712 0 (by decide) (by decide)).trans ((k708 0 (by decide) (by decide)).trans ((k704 0 (by decide) (by decide)).trans ((k700 0 (by decide) (by decide)).trans ((k696 0 (by decide) (by decide)).trans ((k692 0 (by decide) (by decide)).trans ((k688 0 (by decide) (by decide)).trans ((k684 0 (by decide) (by decide)).trans ((k680 0 (by decide) (by decide)).trans ((k676 0 (by decide) (by decide)).trans arg0)))))))))),BitVec.add_comm,addrPlus] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h716.pc,h716.sp,rfl,rfl⟩)
  obtain ⟨s724,h724,p720,v720,k720,m720⟩ := readAt ha he h720 (by decide) 6 6 0 (by decide) rfl
    (vb.last.word he) (by rw [v716];exact BitVec.add_zero _) (a.first 112) (vb.last.value)
  obtain ⟨s728,h728,p724,v724,k724,m724⟩ := readAt ha he h724 (by decide) 7 4 0 (by decide) rfl
    (vb.payments.stop.word he) (by rw [((k720 4 (by decide) (by decide)).trans ((k716 4 (by decide) (by decide)).trans ((k712 4 (by decide) (by decide)).trans v708)))];exact BitVec.add_zero _) (a.first 104) (vb.payments.stop.value)
  obtain ⟨s732,h732,p728,v728,k728,m728⟩ := register ha h728 (by decide) (show (ops e a)[182]! = regOp .SUB (r 6) (r 6) (r 7) from rfl) rfl rfl
    6 (by decide) (addr (a.space 104)) (by rw [subRegStep,((k724 6 (by decide) (by decide)).trans v720),v724,addrMinus (vb.ordered)] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h728.pc,h728.sp,rfl,rfl⟩)
  let s736 := flags s732 (addr (a.space 104)) (addr (a.bidSize))
  have h736 : Ready e m a 184 s736 := h732.flags _ _
  have p732 := one (t:=s736) ha h732 (by decide) (show (ops e a)[183]! = regOp .SUBS .xzr (r 6) (r 3) from rfl) rfl rfl
    (by rw [cmpStep,v728,((k728 3 (by decide) (by decide)).trans ((k724 3 (by decide) (by decide)).trans ((k720 3 (by decide) (by decide)).trans ((k716 3 (by decide) (by decide)).trans ((k712 3 (by decide) (by decide)).trans ((k708 3 (by decide) (by decide)).trans ((k704 3 (by decide) (by decide)).trans v700)))))))] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h732.pc,h732.sp,rfl,rfl⟩)
  by_cases ok : a.bidSize ≤ a.space 104
  · simp only [ite_eq_left ok]
    let s740 := s736.advancePC
    have h740 : Ready e m a 185 s740 := h736.inc
    have p736 := one (t:=s740) ha h736 (by decide) (show (ops e a)[184]! = .bCond .CC (188) from rfl) rfl rfl
      (by rw [branch _ _ _ _ false (show ConditionHolds .CC s736.pstate = false from (condCC (addr (a.space 104)) (addr (a.bidSize))).trans (by apply Bool.eq_iff_iff.mpr;rw [decide_eq_true_eq,BitVec.lt_def,addrNat (show a.space 104 < cap from Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_of_le_of_lt vb.last.inside he.extentLt)),addrNat (show a.bidSize < cap by rw [← vb.size];exact SaturatingSub.u64At_lt _ _)];simp <;> omega))] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h736.pc,h736.sp,rfl,rfl⟩)
    have k736 : ∀ d, get s740 d = get s736 d := fun d => getPc s736 d _
    have m736 : s740.mem = s736.mem := memPC s736 _
    exact ⟨s740,⟨h740,
        ((k736 0).trans ((k728 0 (by decide) (by decide)).trans ((k724 0 (by decide) (by decide)).trans ((k720 0 (by decide) (by decide)).trans ((k716 0 (by decide) (by decide)).trans ((k712 0 (by decide) (by decide)).trans ((k708 0 (by decide) (by decide)).trans ((k704 0 (by decide) (by decide)).trans ((k700 0 (by decide) (by decide)).trans ((k696 0 (by decide) (by decide)).trans ((k692 0 (by decide) (by decide)).trans ((k688 0 (by decide) (by decide)).trans ((k684 0 (by decide) (by decide)).trans ((k680 0 (by decide) (by decide)).trans ((k676 0 (by decide) (by decide)).trans arg0))))))))))))))),
        ((k736 5).trans ((k728 5 (by decide) (by decide)).trans ((k724 5 (by decide) (by decide)).trans ((k720 5 (by decide) (by decide)).trans ((k716 5 (by decide) (by decide)).trans ((k712 5 (by decide) (by decide)).trans ((k708 5 (by decide) (by decide)).trans ((k704 5 (by decide) (by decide)).trans ((k700 5 (by decide) (by decide)).trans ((k696 5 (by decide) (by decide)).trans ((k692 5 (by decide) (by decide)).trans ((k688 5 (by decide) (by decide)).trans ((k684 5 (by decide) (by decide)).trans ((k680 5 (by decide) (by decide)).trans ((k676 5 (by decide) (by decide)).trans arg2))))))))))))))),
        (congrArg (fun b : Arm64.Memory => b.read8) (m736.trans (m728.trans (m724.trans (m720.trans (m716.trans (m712.trans (m708.trans (m704.trans (m700.trans (m696.trans (m692.trans (m688.trans (m684.trans (m680.trans m676))))))))))))))).trans mem⟩,
      (p676.join (p680.join (p684.join (p688.join (p692.join (p696.join (p700.join (p704.join (p708.join (p712.join (p716.join (p720.join (p724.join (p728.join (p732.join p736)))))))))))))))⟩
  · simp only [ite_eq_right ok]
    let s924 := s736.setPC (s736.pc+(188))
    have h924 : Ready e m a 231 s924 := h736.hop (188) (j:=231) rfl
    have p736 := one (t:=s924) ha h736 (by decide) (show (ops e a)[184]! = .bCond .CC (188) from rfl) rfl rfl
      (by rw [branch _ _ _ _ true (show ConditionHolds .CC s736.pstate = true from (condCC (addr (a.space 104)) (addr (a.bidSize))).trans (by apply Bool.eq_iff_iff.mpr;rw [decide_eq_true_eq,BitVec.lt_def,addrNat (show a.space 104 < cap from Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_of_le_of_lt vb.last.inside he.extentLt)),addrNat (show a.bidSize < cap by rw [← vb.size];exact SaturatingSub.u64At_lt _ _)];simp <;> omega))] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h736.pc,h736.sp,rfl,rfl⟩)
    have k736 : ∀ d, get s924 d = get s736 d := fun d => getPc s736 d _
    have m736 : s924.mem = s736.mem := memPC s736 _
    exact ⟨s924,⟨h924,
        (congrArg (fun b : Arm64.Memory => b.read8) (m736.trans (m728.trans (m724.trans (m720.trans (m716.trans (m712.trans (m708.trans (m704.trans (m700.trans (m696.trans (m692.trans (m688.trans (m684.trans (m680.trans m676))))))))))))))).trans mem⟩,
      (p676.join (p680.join (p684.join (p688.join (p692.join (p696.join (p700.join (p704.join (p708.join (p712.join (p716.join (p720.join (p724.join (p728.join (p732.join p736)))))))))))))))⟩

end Lantern.ARM64.BlockRoom

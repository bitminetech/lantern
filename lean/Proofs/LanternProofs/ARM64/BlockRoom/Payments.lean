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

theorem blockPayments (ha : admitted e m a) (he : Entry m a) :
    ∀ {s}, a.fork = .gloas → (backend e m a).payments s →
    ∃ t, (if a.room 96 40 1 then (backend e m a).bid t else (backend e m a).failed t) ∧ (backend e m a).segment s t (ticksPayments a .arm64) := by
  intro s hb hs
  let s616 := s
  obtain ⟨h616,arg0,arg1,arg2,mem⟩ := hs
  have vb := he.parent hb
  have vq := he.execution (parentExecution a hb)
  have vp := vb.payments
  have capacity : a.room 96 40 1 ↔ (a.count 96+1)*5 ≤ a.space 96 / 8 := (wordCapacity a 96 5 1).symm
  simp only [capacity]
  obtain ⟨s620,h620,p616,v616,k616,m616⟩ := register ha h616 (by decide) (show (ops e a)[154]! = movZ 3 0x1 from rfl) rfl rfl
    3 (by decide) (addr 1) (by exact movZStep ..) .none (Event.mk.injEq .. |>.mpr ⟨h616.pc,h616.sp,rfl,rfl⟩)
  obtain ⟨s624,h624,p620,v620,k620,m620⟩ := readAt ha he h620 (by decide) 4 5 96 (by decide) rfl
    (he.tableWord 96 (by decide) (by decide)) (by rw [((k616 5 (by decide) (by decide)).trans arg2)];exact addrPlus _ 96) (a.field 96) (he.layout 96 (by decide) (by decide))
  obtain ⟨s628,h628,p624,v624,k624,m624⟩ := register ha h624 (by decide) (show (ops e a)[156]! = regOp .ADD (r 4) (r 4) (r 0) from rfl) rfl rfl
    4 (by decide) (addr (a.slot 96)) (by rw [addRegStep,v620,((k620 0 (by decide) (by decide)).trans ((k616 0 (by decide) (by decide)).trans arg0)),BitVec.add_comm,addrPlus] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h624.pc,h624.sp,rfl,rfl⟩)
  obtain ⟨s632,h632,p628,v628,k628,m628⟩ := readAt ha he h628 (by decide) 6 5 104 (by decide) rfl
    (he.tableWord 104 (by decide) (by decide)) (by rw [((k624 5 (by decide) (by decide)).trans ((k620 5 (by decide) (by decide)).trans ((k616 5 (by decide) (by decide)).trans arg2)))];exact addrPlus _ 104) (a.field 104) (he.layout 104 (by decide) (by decide))
  obtain ⟨s636,h636,p632,v632,k632,m632⟩ := register ha h632 (by decide) (show (ops e a)[158]! = regOp .ADD (r 6) (r 6) (r 0) from rfl) rfl rfl
    6 (by decide) (addr (a.slot 104)) (by rw [addRegStep,v628,((k628 0 (by decide) (by decide)).trans ((k624 0 (by decide) (by decide)).trans ((k620 0 (by decide) (by decide)).trans ((k616 0 (by decide) (by decide)).trans arg0)))),BitVec.add_comm,addrPlus] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h632.pc,h632.sp,rfl,rfl⟩)
  obtain ⟨s640,h640,p636,v636,k636,m636⟩ := readAt ha he h636 (by decide) 6 6 0 (by decide) rfl
    (vp.stop.word he) (by rw [v632];exact BitVec.add_zero _) (a.first 104) (vp.stop.value)
  obtain ⟨s644,h644,p640,v640,k640,m640⟩ := readAt ha he h640 (by decide) 7 4 0 (by decide) rfl
    (vp.start.word he) (by rw [((k636 4 (by decide) (by decide)).trans ((k632 4 (by decide) (by decide)).trans ((k628 4 (by decide) (by decide)).trans v624)))];exact BitVec.add_zero _) (a.first 96) (vp.start.value)
  obtain ⟨s648,h648,p644,v644,k644,m644⟩ := register ha h644 (by decide) (show (ops e a)[161]! = regOp .SUB (r 6) (r 6) (r 7) from rfl) rfl rfl
    6 (by decide) (addr (a.space 96)) (by rw [subRegStep,((k640 6 (by decide) (by decide)).trans v636),v640,addrMinus (vp.ordered)] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h644.pc,h644.sp,rfl,rfl⟩)
  obtain ⟨s652,h652,p648,v648,k648,m648⟩ := readAt ha he h648 (by decide) 7 4 8 (by decide) rfl
    (vp.word he) (by rw [((k644 4 (by decide) (by decide)).trans ((k640 4 (by decide) (by decide)).trans ((k636 4 (by decide) (by decide)).trans ((k632 4 (by decide) (by decide)).trans ((k628 4 (by decide) (by decide)).trans v624)))))];exact addrPlus _ 8) (a.count 96) (vp.count)
  obtain ⟨s656,h656,p652,v652,k652,m652⟩ := register ha h652 (by decide) (show (ops e a)[163]! = regOp .ADD (r 7) (r 7) (r 3) from rfl) rfl rfl
    7 (by decide) (addr (a.count 96+1)) (by rw [addRegStep,v648,((k648 3 (by decide) (by decide)).trans ((k644 3 (by decide) (by decide)).trans ((k640 3 (by decide) (by decide)).trans ((k636 3 (by decide) (by decide)).trans ((k632 3 (by decide) (by decide)).trans ((k628 3 (by decide) (by decide)).trans ((k624 3 (by decide) (by decide)).trans ((k620 3 (by decide) (by decide)).trans v616)))))))),addrPlus] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h652.pc,h652.sp,rfl,rfl⟩)
  obtain ⟨s660,h660,p656,v656,k656,m656⟩ := register ha h656 (by decide) (show (ops e a)[164]! = .bitfield .W64 .UBFM (r 6) (r 6) 3 63 from rfl) rfl rfl
    6 (by decide) (addr (a.space 96 / 8)) (by have hh : e.prog.evalInst (shr 6 6 3) s656 = (put s656 6 (get s656 6 >>> 3)).advancePC := Lantern.Proofs.ARM64.lantern_seen_size.lsrStep e.prog s656 6 6 3 (by decide);rw [hh,((k652 6 (by decide) (by decide)).trans ((k648 6 (by decide) (by decide)).trans v644)),rightShift _ 3 (vp.spaceLt he)] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h656.pc,h656.sp,rfl,rfl⟩)
  obtain ⟨s664,h664,p660,v660,k660,m660⟩ := register ha h660 (by decide) (show (ops e a)[165]! = movZ 4 0x5 from rfl) rfl rfl
    4 (by decide) (addr 5) (by exact movZStep ..) .none (Event.mk.injEq .. |>.mpr ⟨h660.pc,h660.sp,rfl,rfl⟩)
  obtain ⟨s668,h668,p664,v664,k664,m664⟩ := register ha h664 (by decide) (show (ops e a)[166]! = .dataProc3 .W64 .MADD (r 7) (r 7) (r 4) .xzr from rfl) rfl rfl
    7 (by decide) (addr ((a.count 96+1)*5)) (by rw [product,((k660 7 (by decide) (by decide)).trans ((k656 7 (by decide) (by decide)).trans v652)),v660,addrMul] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h664.pc,h664.sp,rfl,rfl⟩)
  let s672 := flags s668 (addr (a.space 96 / 8)) (addr ((a.count 96+1)*5))
  have h672 : Ready e m a 168 s672 := h668.flags _ _
  have p668 := one (t:=s672) ha h668 (by decide) (show (ops e a)[167]! = regOp .SUBS .xzr (r 6) (r 7) from rfl) rfl rfl
    (by rw [cmpStep,((k664 6 (by decide) (by decide)).trans ((k660 6 (by decide) (by decide)).trans v656)),v664] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h668.pc,h668.sp,rfl,rfl⟩)
  by_cases ok : (a.count 96+1)*5 ≤ a.space 96 / 8
  · simp only [ite_eq_left ok]
    let s676 := s672.advancePC
    have h676 : Ready e m a 169 s676 := h672.inc
    have p672 := one (t:=s676) ha h672 (by decide) (show (ops e a)[168]! = .bCond .CC (252) from rfl) rfl rfl
      (by rw [branch _ _ _ _ false (show ConditionHolds .CC s672.pstate = false from (condCC (addr (a.space 96 / 8)) (addr ((a.count 96+1)*5))).trans (by apply Bool.eq_iff_iff.mpr;rw [decide_eq_true_eq,BitVec.lt_def,addrNat (vp.wordsLt he),addrNat (need96 he vp)];simp <;> omega))] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h672.pc,h672.sp,rfl,rfl⟩)
    have k672 : ∀ d, get s676 d = get s672 d := fun d => getPc s672 d _
    have m672 : s676.mem = s672.mem := memPC s672 _
    exact ⟨s676,⟨h676,
        ((k672 0).trans ((k664 0 (by decide) (by decide)).trans ((k660 0 (by decide) (by decide)).trans ((k656 0 (by decide) (by decide)).trans ((k652 0 (by decide) (by decide)).trans ((k648 0 (by decide) (by decide)).trans ((k644 0 (by decide) (by decide)).trans ((k640 0 (by decide) (by decide)).trans ((k636 0 (by decide) (by decide)).trans ((k632 0 (by decide) (by decide)).trans ((k628 0 (by decide) (by decide)).trans ((k624 0 (by decide) (by decide)).trans ((k620 0 (by decide) (by decide)).trans ((k616 0 (by decide) (by decide)).trans arg0)))))))))))))),
        ((k672 1).trans ((k664 1 (by decide) (by decide)).trans ((k660 1 (by decide) (by decide)).trans ((k656 1 (by decide) (by decide)).trans ((k652 1 (by decide) (by decide)).trans ((k648 1 (by decide) (by decide)).trans ((k644 1 (by decide) (by decide)).trans ((k640 1 (by decide) (by decide)).trans ((k636 1 (by decide) (by decide)).trans ((k632 1 (by decide) (by decide)).trans ((k628 1 (by decide) (by decide)).trans ((k624 1 (by decide) (by decide)).trans ((k620 1 (by decide) (by decide)).trans ((k616 1 (by decide) (by decide)).trans arg1)))))))))))))),
        ((k672 5).trans ((k664 5 (by decide) (by decide)).trans ((k660 5 (by decide) (by decide)).trans ((k656 5 (by decide) (by decide)).trans ((k652 5 (by decide) (by decide)).trans ((k648 5 (by decide) (by decide)).trans ((k644 5 (by decide) (by decide)).trans ((k640 5 (by decide) (by decide)).trans ((k636 5 (by decide) (by decide)).trans ((k632 5 (by decide) (by decide)).trans ((k628 5 (by decide) (by decide)).trans ((k624 5 (by decide) (by decide)).trans ((k620 5 (by decide) (by decide)).trans ((k616 5 (by decide) (by decide)).trans arg2)))))))))))))),
        (congrArg (fun b : Arm64.Memory => b.read8) (m672.trans (m664.trans (m660.trans (m656.trans (m652.trans (m648.trans (m644.trans (m640.trans (m636.trans (m632.trans (m628.trans (m624.trans (m620.trans m616)))))))))))))).trans mem⟩,
      (p616.join (p620.join (p624.join (p628.join (p632.join (p636.join (p640.join (p644.join (p648.join (p652.join (p656.join (p660.join (p664.join (p668.join p672))))))))))))))⟩
  · simp only [ite_eq_right ok]
    let s924 := s672.setPC (s672.pc+(252))
    have h924 : Ready e m a 231 s924 := h672.hop (252) (j:=231) rfl
    have p672 := one (t:=s924) ha h672 (by decide) (show (ops e a)[168]! = .bCond .CC (252) from rfl) rfl rfl
      (by rw [branch _ _ _ _ true (show ConditionHolds .CC s672.pstate = true from (condCC (addr (a.space 96 / 8)) (addr ((a.count 96+1)*5))).trans (by apply Bool.eq_iff_iff.mpr;rw [decide_eq_true_eq,BitVec.lt_def,addrNat (vp.wordsLt he),addrNat (need96 he vp)];simp <;> omega))] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h672.pc,h672.sp,rfl,rfl⟩)
    have k672 : ∀ d, get s924 d = get s672 d := fun d => getPc s672 d _
    have m672 : s924.mem = s672.mem := memPC s672 _
    exact ⟨s924,⟨h924,
        (congrArg (fun b : Arm64.Memory => b.read8) (m672.trans (m664.trans (m660.trans (m656.trans (m652.trans (m648.trans (m644.trans (m640.trans (m636.trans (m632.trans (m628.trans (m624.trans (m620.trans m616)))))))))))))).trans mem⟩,
      (p616.join (p620.join (p624.join (p628.join (p632.join (p636.join (p640.join (p644.join (p648.join (p652.join (p656.join (p660.join (p664.join (p668.join p672))))))))))))))⟩

end Lantern.ARM64.BlockRoom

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

theorem blockBuilderRows (ha : admitted e m a) (he : Entry m a) :
    ∀ {s}, a.fork = .gloas → (backend e m a).builderRows s →
    ∃ t, (if a.room 88 96 a.growth.builders then (backend e m a).payments t else (backend e m a).failed t) ∧ (backend e m a).segment s t (ticksBuilderRows a .arm64) := by
  intro s hb hs
  let s556 := s
  obtain ⟨h556,arg0,arg1,arg2,arg3,mem⟩ := hs
  have vb := he.parent hb
  have vq := he.execution (parentExecution a hb)
  have vp := vb.builders
  have capacity : a.room 88 96 a.growth.builders ↔ (a.count 88+a.growth.builders)*12 ≤ a.space 88 / 8 := (wordCapacity a 88 12 a.growth.builders).symm
  simp only [capacity]
  obtain ⟨s560,h560,p556,v556,k556,m556⟩ := readAt ha he h556 (by decide) 3 2 64 (by decide) rfl
    (he.bodyWord (by unfold Args.query;omega) (by have := vb.fit;unfold Args.query;omega) (by have := he.bodyAligned;have al := vq.alignment;unfold Args.query;omega)) (by rw [arg3];exact addrPlus _ 64) (a.growth.builders) (vb.buildersEq)
  obtain ⟨s564,h564,p560,v560,k560,m560⟩ := readAt ha he h560 (by decide) 4 5 88 (by decide) rfl
    (he.tableWord 88 (by decide) (by decide)) (by rw [((k556 5 (by decide) (by decide)).trans arg2)];exact addrPlus _ 88) (a.field 88) (he.layout 88 (by decide) (by decide))
  obtain ⟨s568,h568,p564,v564,k564,m564⟩ := register ha h564 (by decide) (show (ops e a)[141]! = regOp .ADD (r 4) (r 4) (r 0) from rfl) rfl rfl
    4 (by decide) (addr (a.slot 88)) (by rw [addRegStep,v560,((k560 0 (by decide) (by decide)).trans ((k556 0 (by decide) (by decide)).trans arg0)),BitVec.add_comm,addrPlus] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h564.pc,h564.sp,rfl,rfl⟩)
  obtain ⟨s572,h572,p568,v568,k568,m568⟩ := readAt ha he h568 (by decide) 6 5 96 (by decide) rfl
    (he.tableWord 96 (by decide) (by decide)) (by rw [((k564 5 (by decide) (by decide)).trans ((k560 5 (by decide) (by decide)).trans ((k556 5 (by decide) (by decide)).trans arg2)))];exact addrPlus _ 96) (a.field 96) (he.layout 96 (by decide) (by decide))
  obtain ⟨s576,h576,p572,v572,k572,m572⟩ := register ha h572 (by decide) (show (ops e a)[143]! = regOp .ADD (r 6) (r 6) (r 0) from rfl) rfl rfl
    6 (by decide) (addr (a.slot 96)) (by rw [addRegStep,v568,((k568 0 (by decide) (by decide)).trans ((k564 0 (by decide) (by decide)).trans ((k560 0 (by decide) (by decide)).trans ((k556 0 (by decide) (by decide)).trans arg0)))),BitVec.add_comm,addrPlus] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h572.pc,h572.sp,rfl,rfl⟩)
  obtain ⟨s580,h580,p576,v576,k576,m576⟩ := readAt ha he h576 (by decide) 6 6 0 (by decide) rfl
    (vp.stop.word he) (by rw [v572];exact BitVec.add_zero _) (a.first 96) (vp.stop.value)
  obtain ⟨s584,h584,p580,v580,k580,m580⟩ := readAt ha he h580 (by decide) 7 4 0 (by decide) rfl
    (vp.start.word he) (by rw [((k576 4 (by decide) (by decide)).trans ((k572 4 (by decide) (by decide)).trans ((k568 4 (by decide) (by decide)).trans v564)))];exact BitVec.add_zero _) (a.first 88) (vp.start.value)
  obtain ⟨s588,h588,p584,v584,k584,m584⟩ := register ha h584 (by decide) (show (ops e a)[146]! = regOp .SUB (r 6) (r 6) (r 7) from rfl) rfl rfl
    6 (by decide) (addr (a.space 88)) (by rw [subRegStep,((k580 6 (by decide) (by decide)).trans v576),v580,addrMinus (vp.ordered)] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h584.pc,h584.sp,rfl,rfl⟩)
  obtain ⟨s592,h592,p588,v588,k588,m588⟩ := readAt ha he h588 (by decide) 7 4 8 (by decide) rfl
    (vp.word he) (by rw [((k584 4 (by decide) (by decide)).trans ((k580 4 (by decide) (by decide)).trans ((k576 4 (by decide) (by decide)).trans ((k572 4 (by decide) (by decide)).trans ((k568 4 (by decide) (by decide)).trans v564)))))];exact addrPlus _ 8) (a.count 88) (vp.count)
  obtain ⟨s596,h596,p592,v592,k592,m592⟩ := register ha h592 (by decide) (show (ops e a)[148]! = regOp .ADD (r 7) (r 7) (r 3) from rfl) rfl rfl
    7 (by decide) (addr (a.count 88+a.growth.builders)) (by rw [addRegStep,v588,((k588 3 (by decide) (by decide)).trans ((k584 3 (by decide) (by decide)).trans ((k580 3 (by decide) (by decide)).trans ((k576 3 (by decide) (by decide)).trans ((k572 3 (by decide) (by decide)).trans ((k568 3 (by decide) (by decide)).trans ((k564 3 (by decide) (by decide)).trans ((k560 3 (by decide) (by decide)).trans v556)))))))),addrPlus] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h592.pc,h592.sp,rfl,rfl⟩)
  obtain ⟨s600,h600,p596,v596,k596,m596⟩ := register ha h596 (by decide) (show (ops e a)[149]! = .bitfield .W64 .UBFM (r 6) (r 6) 3 63 from rfl) rfl rfl
    6 (by decide) (addr (a.space 88 / 8)) (by have hh : e.prog.evalInst (shr 6 6 3) s596 = (put s596 6 (get s596 6 >>> 3)).advancePC := Lantern.Proofs.ARM64.lantern_seen_size.lsrStep e.prog s596 6 6 3 (by decide);rw [hh,((k592 6 (by decide) (by decide)).trans ((k588 6 (by decide) (by decide)).trans v584)),rightShift _ 3 (vp.spaceLt he)] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h596.pc,h596.sp,rfl,rfl⟩)
  obtain ⟨s604,h604,p600,v600,k600,m600⟩ := register ha h600 (by decide) (show (ops e a)[150]! = movZ 4 0xc from rfl) rfl rfl
    4 (by decide) (addr 12) (by exact movZStep ..) .none (Event.mk.injEq .. |>.mpr ⟨h600.pc,h600.sp,rfl,rfl⟩)
  obtain ⟨s608,h608,p604,v604,k604,m604⟩ := register ha h604 (by decide) (show (ops e a)[151]! = .dataProc3 .W64 .MADD (r 7) (r 7) (r 4) .xzr from rfl) rfl rfl
    7 (by decide) (addr ((a.count 88+a.growth.builders)*12)) (by rw [product,((k600 7 (by decide) (by decide)).trans ((k596 7 (by decide) (by decide)).trans v592)),v600,addrMul] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h604.pc,h604.sp,rfl,rfl⟩)
  let s612 := flags s608 (addr (a.space 88 / 8)) (addr ((a.count 88+a.growth.builders)*12))
  have h612 : Ready e m a 153 s612 := h608.flags _ _
  have p608 := one (t:=s612) ha h608 (by decide) (show (ops e a)[152]! = regOp .SUBS .xzr (r 6) (r 7) from rfl) rfl rfl
    (by rw [cmpStep,((k604 6 (by decide) (by decide)).trans ((k600 6 (by decide) (by decide)).trans v596)),v604] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h608.pc,h608.sp,rfl,rfl⟩)
  by_cases ok : (a.count 88+a.growth.builders)*12 ≤ a.space 88 / 8
  · simp only [ite_eq_left ok]
    let s616 := s612.advancePC
    have h616 : Ready e m a 154 s616 := h612.inc
    have p612 := one (t:=s616) ha h612 (by decide) (show (ops e a)[153]! = .bCond .CC (312) from rfl) rfl rfl
      (by rw [branch _ _ _ _ false (show ConditionHolds .CC s612.pstate = false from (condCC (addr (a.space 88 / 8)) (addr ((a.count 88+a.growth.builders)*12))).trans (by apply Bool.eq_iff_iff.mpr;rw [decide_eq_true_eq,BitVec.lt_def,addrNat (vp.wordsLt he),addrNat (need88 he vp vb.bound)];simp <;> omega))] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h612.pc,h612.sp,rfl,rfl⟩)
    have k612 : ∀ d, get s616 d = get s612 d := fun d => getPc s612 d _
    have m612 : s616.mem = s612.mem := memPC s612 _
    exact ⟨s616,⟨h616,
        ((k612 0).trans ((k604 0 (by decide) (by decide)).trans ((k600 0 (by decide) (by decide)).trans ((k596 0 (by decide) (by decide)).trans ((k592 0 (by decide) (by decide)).trans ((k588 0 (by decide) (by decide)).trans ((k584 0 (by decide) (by decide)).trans ((k580 0 (by decide) (by decide)).trans ((k576 0 (by decide) (by decide)).trans ((k572 0 (by decide) (by decide)).trans ((k568 0 (by decide) (by decide)).trans ((k564 0 (by decide) (by decide)).trans ((k560 0 (by decide) (by decide)).trans ((k556 0 (by decide) (by decide)).trans arg0)))))))))))))),
        ((k612 1).trans ((k604 1 (by decide) (by decide)).trans ((k600 1 (by decide) (by decide)).trans ((k596 1 (by decide) (by decide)).trans ((k592 1 (by decide) (by decide)).trans ((k588 1 (by decide) (by decide)).trans ((k584 1 (by decide) (by decide)).trans ((k580 1 (by decide) (by decide)).trans ((k576 1 (by decide) (by decide)).trans ((k572 1 (by decide) (by decide)).trans ((k568 1 (by decide) (by decide)).trans ((k564 1 (by decide) (by decide)).trans ((k560 1 (by decide) (by decide)).trans ((k556 1 (by decide) (by decide)).trans arg1)))))))))))))),
        ((k612 5).trans ((k604 5 (by decide) (by decide)).trans ((k600 5 (by decide) (by decide)).trans ((k596 5 (by decide) (by decide)).trans ((k592 5 (by decide) (by decide)).trans ((k588 5 (by decide) (by decide)).trans ((k584 5 (by decide) (by decide)).trans ((k580 5 (by decide) (by decide)).trans ((k576 5 (by decide) (by decide)).trans ((k572 5 (by decide) (by decide)).trans ((k568 5 (by decide) (by decide)).trans ((k564 5 (by decide) (by decide)).trans ((k560 5 (by decide) (by decide)).trans ((k556 5 (by decide) (by decide)).trans arg2)))))))))))))),
        (congrArg (fun b : Arm64.Memory => b.read8) (m612.trans (m604.trans (m600.trans (m596.trans (m592.trans (m588.trans (m584.trans (m580.trans (m576.trans (m572.trans (m568.trans (m564.trans (m560.trans m556)))))))))))))).trans mem⟩,
      (p556.join (p560.join (p564.join (p568.join (p572.join (p576.join (p580.join (p584.join (p588.join (p592.join (p596.join (p600.join (p604.join (p608.join p612))))))))))))))⟩
  · simp only [ite_eq_right ok]
    let s924 := s612.setPC (s612.pc+(312))
    have h924 : Ready e m a 231 s924 := h612.hop (312) (j:=231) rfl
    have p612 := one (t:=s924) ha h612 (by decide) (show (ops e a)[153]! = .bCond .CC (312) from rfl) rfl rfl
      (by rw [branch _ _ _ _ true (show ConditionHolds .CC s612.pstate = true from (condCC (addr (a.space 88 / 8)) (addr ((a.count 88+a.growth.builders)*12))).trans (by apply Bool.eq_iff_iff.mpr;rw [decide_eq_true_eq,BitVec.lt_def,addrNat (vp.wordsLt he),addrNat (need88 he vp vb.bound)];simp <;> omega))] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h612.pc,h612.sp,rfl,rfl⟩)
    have k612 : ∀ d, get s924 d = get s612 d := fun d => getPc s612 d _
    have m612 : s924.mem = s612.mem := memPC s612 _
    exact ⟨s924,⟨h924,
        (congrArg (fun b : Arm64.Memory => b.read8) (m612.trans (m604.trans (m600.trans (m596.trans (m592.trans (m588.trans (m584.trans (m580.trans (m576.trans (m572.trans (m568.trans (m564.trans (m560.trans m556)))))))))))))).trans mem⟩,
      (p556.join (p560.join (p564.join (p568.join (p572.join (p576.join (p580.join (p584.join (p588.join (p592.join (p596.join (p600.join (p604.join (p608.join p612))))))))))))))⟩

end Lantern.ARM64.BlockRoom

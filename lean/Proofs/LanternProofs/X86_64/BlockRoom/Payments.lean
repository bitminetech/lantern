import LanternProofs.BlockRoom.Backend
import LanternProofs.X86_64.BlockRoom.Frame
namespace Lantern.X86_64.BlockRoom

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.BlockRoom Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 14000000
set_option maxRecDepth 8192

open Lantern.Proofs.X86_64.lantern_node_eth1_check
  (slot sp retAddr push pop subSp addSp moveSp pushState popState pushStep popStep subStep addStep
    savedWords frameMemory frameWord frameReturnWord stackHeight addrSlot writeOutside)

variable {e : Env} {m : Memory} {a : Args} {s b : Cpu} {i : Nat}

open Lantern.Proofs.X86_64.lantern_node_eth1_check
  (putRegSame putRegOther setRegSame setRegOther setSp put returned retStep retInst)

theorem blockPayments (ha : admitted e m a) (he : Entry m a) :
    ∀ {s}, a.fork = .gloas → (backend e m a).payments s →
    ∃ t, (if a.room 96 40 1 then (backend e m a).bid t else (backend e m a).failed t) ∧ (backend e m a).segment s t (ticksPayments a .x86_64) := by
  intro s594 hb hs
  obtain ⟨h594,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,mem⟩ := hs
  have vb := he.parent hb
  have vq := he.execution (parentExecution a hb)
  have vp := vb.payments
  have capacity : a.room 96 40 1 ↔ (a.count 96+1)*5 ≤ a.space 96 / 8 := (wordCapacity a 96 5 1).symm
  simp only [capacity]
  obtain ⟨s600,E594⟩ : ∃ t, t = step i594 s594 := ⟨_,rfl⟩
  have p594 := atom ha h594 (op:=i594) rfl (by change 600 ≤ 868;decide) E594 rfl rfl rfl .none rfl
  obtain ⟨T594,U594,k594⟩ := i594Write h594.atPc E594
  obtain ⟨h600,m594⟩ := h594.same T594
  have v594 : s600.regs.get .r11 = addr (1) := by rw [U594] <;> rfl
  obtain ⟨s604,E600⟩ : ∃ t, t = step i600 s600 := ⟨_,rfl⟩
  have L600 : s600.regs.get .r10 + 96 = addr (a.table+96) := by rw [((k594 .r10 (by decide)).trans arg2)] <;> exact addrPlus _ 96
  have A600 : accessOf i600 s600 = [⟨false,addr (a.table+96),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i600,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L600
  have p600 := atom ha h600 (op:=i600) rfl (by change 604 ≤ 868;decide) E600 rfl rfl rfl (.read (a.table+96)) A600
  obtain ⟨T600,U600,k600⟩ := i600Write h600.atPc E600
  obtain ⟨h604,m600⟩ := h600.same T600
  have v600 : s604.regs.get .rcx = addr (a.field 96) := by rw [U600,L600,h600.read ha he (he.tableWord 96 (by decide) (by decide)) (he.layout 96 (by decide) (by decide))] <;> rfl
  obtain ⟨s607,E604⟩ : ∃ t, t = step i604 s604 := ⟨_,rfl⟩
  have p604 := atom ha h604 (op:=i604) rfl (by change 607 ≤ 868;decide) E604 rfl rfl rfl .none rfl
  obtain ⟨T604,U604,k604⟩ := i604Write h604.atPc E604
  obtain ⟨h607,m604⟩ := h604.same T604
  have v604 : s607.regs.get .rcx = addr (a.slot 96) := by rw [U604,v600,((k600 .rdi (by decide)).trans ((k594 .rdi (by decide)).trans arg0)),BitVec.add_comm,addrPlus] <;> rfl
  obtain ⟨s611,E607⟩ : ∃ t, t = step i607 s607 := ⟨_,rfl⟩
  have L607 : s607.regs.get .r10 + 104 = addr (a.table+104) := by rw [((k604 .r10 (by decide)).trans ((k600 .r10 (by decide)).trans ((k594 .r10 (by decide)).trans arg2)))] <;> exact addrPlus _ 104
  have A607 : accessOf i607 s607 = [⟨false,addr (a.table+104),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i607,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L607
  have p607 := atom ha h607 (op:=i607) rfl (by change 611 ≤ 868;decide) E607 rfl rfl rfl (.read (a.table+104)) A607
  obtain ⟨T607,U607,k607⟩ := i607Write h607.atPc E607
  obtain ⟨h611,m607⟩ := h607.same T607
  have v607 : s611.regs.get .rdx = addr (a.field 104) := by rw [U607,L607,h607.read ha he (he.tableWord 104 (by decide) (by decide)) (he.layout 104 (by decide) (by decide))] <;> rfl
  obtain ⟨s614,E611⟩ : ∃ t, t = step i611 s611 := ⟨_,rfl⟩
  have p611 := atom ha h611 (op:=i611) rfl (by change 614 ≤ 868;decide) E611 rfl rfl rfl .none rfl
  obtain ⟨T611,U611,k611⟩ := i611Write h611.atPc E611
  obtain ⟨h614,m611⟩ := h611.same T611
  have v611 : s614.regs.get .rdx = addr (a.slot 104) := by rw [U611,v607,((k607 .rdi (by decide)).trans ((k604 .rdi (by decide)).trans ((k600 .rdi (by decide)).trans ((k594 .rdi (by decide)).trans arg0)))),BitVec.add_comm,addrPlus] <;> rfl
  obtain ⟨s617,E614⟩ : ∃ t, t = step i614 s614 := ⟨_,rfl⟩
  have L614 : s614.regs.get .rdx = addr (a.slot 104) := by rw [v611]
  have A614 : accessOf i614 s614 = [⟨false,addr (a.slot 104),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i614,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L614
  have p614 := atom ha h614 (op:=i614) rfl (by change 617 ≤ 868;decide) E614 rfl rfl rfl (.read (a.slot 104)) A614
  obtain ⟨T614,U614,k614⟩ := i614Write h614.atPc E614
  obtain ⟨h617,m614⟩ := h614.same T614
  have v614 : s617.regs.get .rdx = addr (a.first 104) := by rw [U614,L614,h614.read ha he (vp.stop.word he) (vp.stop.value)] <;> rfl
  obtain ⟨s620,E617⟩ : ∃ t, t = step i617 s617 := ⟨_,rfl⟩
  have L617 : s617.regs.get .rcx = addr (a.slot 96) := by rw [((k614 .rcx (by decide)).trans ((k611 .rcx (by decide)).trans ((k607 .rcx (by decide)).trans v604)))]
  have A617 : accessOf i617 s617 = [⟨false,addr (a.slot 96),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i617,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L617
  have p617 := atom ha h617 (op:=i617) rfl (by change 620 ≤ 868;decide) E617 rfl rfl rfl (.read (a.slot 96)) A617
  obtain ⟨T617,U617,k617⟩ := i617Write h617.atPc E617
  obtain ⟨h620,m617⟩ := h617.same T617
  have v617 : s620.regs.get .rax = addr (a.first 96) := by rw [U617,L617,h617.read ha he (vp.start.word he) (vp.start.value)] <;> rfl
  obtain ⟨s623,E620⟩ : ∃ t, t = step i620 s620 := ⟨_,rfl⟩
  have p620 := atom ha h620 (op:=i620) rfl (by change 623 ≤ 868;decide) E620 rfl rfl rfl .none rfl
  obtain ⟨T620,U620,k620⟩ := i620Write h620.atPc E620
  obtain ⟨h623,m620⟩ := h620.same T620
  have v620 : s623.regs.get .rdx = addr (a.space 96) := by rw [U620,((k617 .rdx (by decide)).trans v614),v617,addrMinus (vp.ordered)] <;> rfl
  obtain ⟨s627,E623⟩ : ∃ t, t = step i623 s623 := ⟨_,rfl⟩
  have L623 : s623.regs.get .rcx + 8 = addr (a.slot 96+8) := by rw [((k620 .rcx (by decide)).trans ((k617 .rcx (by decide)).trans ((k614 .rcx (by decide)).trans ((k611 .rcx (by decide)).trans ((k607 .rcx (by decide)).trans v604)))))] <;> exact addrPlus _ 8
  have A623 : accessOf i623 s623 = [⟨false,addr (a.slot 96+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i623,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L623
  have p623 := atom ha h623 (op:=i623) rfl (by change 627 ≤ 868;decide) E623 rfl rfl rfl (.read (a.slot 96+8)) A623
  obtain ⟨T623,U623,k623⟩ := i623Write h623.atPc E623
  obtain ⟨h627,m623⟩ := h623.same T623
  have v623 : s627.regs.get .rax = addr (a.count 96) := by rw [U623,L623,h623.read ha he (vp.word he) (vp.count)] <;> rfl
  obtain ⟨s630,E627⟩ : ∃ t, t = step i627 s627 := ⟨_,rfl⟩
  have p627 := atom ha h627 (op:=i627) rfl (by change 630 ≤ 868;decide) E627 rfl rfl rfl .none rfl
  obtain ⟨T627,U627,k627⟩ := i627Write h627.atPc E627
  obtain ⟨h630,m627⟩ := h627.same T627
  have v627 : s630.regs.get .rax = addr (a.count 96+1) := by rw [U627,v623,((k623 .r11 (by decide)).trans ((k620 .r11 (by decide)).trans ((k617 .r11 (by decide)).trans ((k614 .r11 (by decide)).trans ((k611 .r11 (by decide)).trans ((k607 .r11 (by decide)).trans ((k604 .r11 (by decide)).trans ((k600 .r11 (by decide)).trans v594)))))))),addrPlus] <;> rfl
  obtain ⟨s634,E630⟩ : ∃ t, t = step i630 s630 := ⟨_,rfl⟩
  have p630 := atom ha h630 (op:=i630) rfl (by change 634 ≤ 868;decide) E630 rfl rfl rfl .none rfl
  obtain ⟨T630,U630,k630⟩ := i630Write h630.atPc E630
  obtain ⟨h634,m630⟩ := h630.same T630
  have v630 : s634.regs.get .rdx = addr (a.space 96 / 8) := by rw [U630,((k627 .rdx (by decide)).trans ((k623 .rdx (by decide)).trans v620)),rightShift _ 3 (vp.spaceLt he)] <;> rfl
  obtain ⟨s639,E634⟩ : ∃ t, t = step i634 s634 := ⟨_,rfl⟩
  have p634 := atom ha h634 (op:=i634) rfl (by change 639 ≤ 868;decide) E634 rfl rfl rfl .none rfl
  obtain ⟨T634,U634,k634⟩ := i634Write h634.atPc E634
  obtain ⟨h639,m634⟩ := h634.same T634
  have v634 : s639.regs.get .rcx = addr (5) := by rw [U634] <;> rfl
  obtain ⟨s643,E639⟩ : ∃ t, t = step i639 s639 := ⟨_,rfl⟩
  have p639 := atom ha h639 (op:=i639) rfl (by change 643 ≤ 868;decide) E639 rfl rfl rfl .none rfl
  obtain ⟨T639,U639,k639⟩ := i639Write h639.atPc E639
  obtain ⟨h643,m639⟩ := h639.same T639
  have v639 : s643.regs.get .rax = addr ((a.count 96+1)*5) := by rw [U639,((k634 .rax (by decide)).trans ((k630 .rax (by decide)).trans v627)),v634,addrMul] <;> rfl
  obtain ⟨s646,E643⟩ : ∃ t, t = step i643 s643 := ⟨_,rfl⟩
  have p643 := atom ha h643 (op:=i643) rfl (by change 646 ≤ 868;decide) E643 rfl rfl rfl .none rfl
  obtain ⟨T643,F643,k643⟩ := i643Write h643.atPc E643
  obtain ⟨h646,m643⟩ := h643.same T643
  by_cases ok : (a.count 96+1)*5 ≤ a.space 96 / 8
  · simp only [ite_eq_left ok]
    obtain ⟨s652,E646⟩ : ∃ t, t = step i646 s646 := ⟨_,rfl⟩
    have p646 := atom ha h646 (op:=i646) rfl (by change 652 ≤ 868;decide) E646 rfl rfl rfl .none rfl
    have flag646 : Cc.eval .b s646.flags = false := by
      rw [F643,((k639 .rdx (by decide)).trans ((k634 .rdx (by decide)).trans v630)),v639,below _ _ (vp.wordsLt he) (need96 he vp)];exact decide_eq_false (Nat.not_lt.mpr ok)
    obtain ⟨T646,k646,_⟩ := jump646 ha h646.atPc h646.guard E646 false flag646
    obtain ⟨h652,m646⟩ := h646.same T646
    exact ⟨s652,⟨h652,
        ((congrArg (fun b => b.get .rdi) k646).trans ((congrArg (fun b => b.get .rdi) k643).trans ((k639 .rdi (by decide)).trans ((k634 .rdi (by decide)).trans ((k630 .rdi (by decide)).trans ((k627 .rdi (by decide)).trans ((k623 .rdi (by decide)).trans ((k620 .rdi (by decide)).trans ((k617 .rdi (by decide)).trans ((k614 .rdi (by decide)).trans ((k611 .rdi (by decide)).trans ((k607 .rdi (by decide)).trans ((k604 .rdi (by decide)).trans ((k600 .rdi (by decide)).trans ((k594 .rdi (by decide)).trans arg0))))))))))))))),
        ((congrArg (fun b => b.get .rsi) k646).trans ((congrArg (fun b => b.get .rsi) k643).trans ((k639 .rsi (by decide)).trans ((k634 .rsi (by decide)).trans ((k630 .rsi (by decide)).trans ((k627 .rsi (by decide)).trans ((k623 .rsi (by decide)).trans ((k620 .rsi (by decide)).trans ((k617 .rsi (by decide)).trans ((k614 .rsi (by decide)).trans ((k611 .rsi (by decide)).trans ((k607 .rsi (by decide)).trans ((k604 .rsi (by decide)).trans ((k600 .rsi (by decide)).trans ((k594 .rsi (by decide)).trans arg1))))))))))))))),
        ((congrArg (fun b => b.get .r10) k646).trans ((congrArg (fun b => b.get .r10) k643).trans ((k639 .r10 (by decide)).trans ((k634 .r10 (by decide)).trans ((k630 .r10 (by decide)).trans ((k627 .r10 (by decide)).trans ((k623 .r10 (by decide)).trans ((k620 .r10 (by decide)).trans ((k617 .r10 (by decide)).trans ((k614 .r10 (by decide)).trans ((k611 .r10 (by decide)).trans ((k607 .r10 (by decide)).trans ((k604 .r10 (by decide)).trans ((k600 .r10 (by decide)).trans ((k594 .r10 (by decide)).trans arg2))))))))))))))),
        ((congrArg (fun b => b.get .rbx) k646).trans ((congrArg (fun b => b.get .rbx) k643).trans ((k639 .rbx (by decide)).trans ((k634 .rbx (by decide)).trans ((k630 .rbx (by decide)).trans ((k627 .rbx (by decide)).trans ((k623 .rbx (by decide)).trans ((k620 .rbx (by decide)).trans ((k617 .rbx (by decide)).trans ((k614 .rbx (by decide)).trans ((k611 .rbx (by decide)).trans ((k607 .rbx (by decide)).trans ((k604 .rbx (by decide)).trans ((k600 .rbx (by decide)).trans ((k594 .rbx (by decide)).trans arg3))))))))))))))),
        ((congrArg (fun b => b.get .rbp) k646).trans ((congrArg (fun b => b.get .rbp) k643).trans ((k639 .rbp (by decide)).trans ((k634 .rbp (by decide)).trans ((k630 .rbp (by decide)).trans ((k627 .rbp (by decide)).trans ((k623 .rbp (by decide)).trans ((k620 .rbp (by decide)).trans ((k617 .rbp (by decide)).trans ((k614 .rbp (by decide)).trans ((k611 .rbp (by decide)).trans ((k607 .rbp (by decide)).trans ((k604 .rbp (by decide)).trans ((k600 .rbp (by decide)).trans ((k594 .rbp (by decide)).trans arg4))))))))))))))),
        ((congrArg (fun b => b.get .r12) k646).trans ((congrArg (fun b => b.get .r12) k643).trans ((k639 .r12 (by decide)).trans ((k634 .r12 (by decide)).trans ((k630 .r12 (by decide)).trans ((k627 .r12 (by decide)).trans ((k623 .r12 (by decide)).trans ((k620 .r12 (by decide)).trans ((k617 .r12 (by decide)).trans ((k614 .r12 (by decide)).trans ((k611 .r12 (by decide)).trans ((k607 .r12 (by decide)).trans ((k604 .r12 (by decide)).trans ((k600 .r12 (by decide)).trans ((k594 .r12 (by decide)).trans arg5))))))))))))))),
        ((congrArg (fun b => b.get .r13) k646).trans ((congrArg (fun b => b.get .r13) k643).trans ((k639 .r13 (by decide)).trans ((k634 .r13 (by decide)).trans ((k630 .r13 (by decide)).trans ((k627 .r13 (by decide)).trans ((k623 .r13 (by decide)).trans ((k620 .r13 (by decide)).trans ((k617 .r13 (by decide)).trans ((k614 .r13 (by decide)).trans ((k611 .r13 (by decide)).trans ((k607 .r13 (by decide)).trans ((k604 .r13 (by decide)).trans ((k600 .r13 (by decide)).trans ((k594 .r13 (by decide)).trans arg6))))))))))))))),
        ((congrArg (fun b => b.get .r14) k646).trans ((congrArg (fun b => b.get .r14) k643).trans ((k639 .r14 (by decide)).trans ((k634 .r14 (by decide)).trans ((k630 .r14 (by decide)).trans ((k627 .r14 (by decide)).trans ((k623 .r14 (by decide)).trans ((k620 .r14 (by decide)).trans ((k617 .r14 (by decide)).trans ((k614 .r14 (by decide)).trans ((k611 .r14 (by decide)).trans ((k607 .r14 (by decide)).trans ((k604 .r14 (by decide)).trans ((k600 .r14 (by decide)).trans ((k594 .r14 (by decide)).trans arg7))))))))))))))),
        ((congrArg (fun b => b.get .r15) k646).trans ((congrArg (fun b => b.get .r15) k643).trans ((k639 .r15 (by decide)).trans ((k634 .r15 (by decide)).trans ((k630 .r15 (by decide)).trans ((k627 .r15 (by decide)).trans ((k623 .r15 (by decide)).trans ((k620 .r15 (by decide)).trans ((k617 .r15 (by decide)).trans ((k614 .r15 (by decide)).trans ((k611 .r15 (by decide)).trans ((k607 .r15 (by decide)).trans ((k604 .r15 (by decide)).trans ((k600 .r15 (by decide)).trans ((k594 .r15 (by decide)).trans arg8))))))))))))))),
        ((congrArg Mem.read m646).trans ((congrArg Mem.read m643).trans ((congrArg Mem.read m639).trans ((congrArg Mem.read m634).trans ((congrArg Mem.read m630).trans ((congrArg Mem.read m627).trans ((congrArg Mem.read m623).trans ((congrArg Mem.read m620).trans ((congrArg Mem.read m617).trans ((congrArg Mem.read m614).trans ((congrArg Mem.read m611).trans ((congrArg Mem.read m607).trans ((congrArg Mem.read m604).trans ((congrArg Mem.read m600).trans ((congrArg Mem.read m594).trans mem)))))))))))))))⟩,
      (p594.join (p600.join (p604.join (p607.join (p611.join (p614.join (p617.join (p620.join (p623.join (p627.join (p630.join (p634.join (p639.join (p643.join p646))))))))))))))⟩
  · simp only [ite_eq_right ok]
    obtain ⟨s862,E646⟩ : ∃ t, t = step i646 s646 := ⟨_,rfl⟩
    have p646 := atom ha h646 (op:=i646) rfl (by change 652 ≤ 868;decide) E646 rfl rfl rfl .none rfl
    have flag646 : Cc.eval .b s646.flags = true := by
      rw [F643,((k639 .rdx (by decide)).trans ((k634 .rdx (by decide)).trans v630)),v639,below _ _ (vp.wordsLt he) (need96 he vp)];exact decide_eq_true (Nat.lt_of_not_le ok)
    obtain ⟨T646,k646,_⟩ := jump646 ha h646.atPc h646.guard E646 true flag646
    obtain ⟨h862,m646⟩ := h646.same T646
    exact ⟨s862,⟨h862,
        ((congrArg (fun b => b.get .rbx) k646).trans ((congrArg (fun b => b.get .rbx) k643).trans ((k639 .rbx (by decide)).trans ((k634 .rbx (by decide)).trans ((k630 .rbx (by decide)).trans ((k627 .rbx (by decide)).trans ((k623 .rbx (by decide)).trans ((k620 .rbx (by decide)).trans ((k617 .rbx (by decide)).trans ((k614 .rbx (by decide)).trans ((k611 .rbx (by decide)).trans ((k607 .rbx (by decide)).trans ((k604 .rbx (by decide)).trans ((k600 .rbx (by decide)).trans ((k594 .rbx (by decide)).trans arg3))))))))))))))),
        ((congrArg (fun b => b.get .rbp) k646).trans ((congrArg (fun b => b.get .rbp) k643).trans ((k639 .rbp (by decide)).trans ((k634 .rbp (by decide)).trans ((k630 .rbp (by decide)).trans ((k627 .rbp (by decide)).trans ((k623 .rbp (by decide)).trans ((k620 .rbp (by decide)).trans ((k617 .rbp (by decide)).trans ((k614 .rbp (by decide)).trans ((k611 .rbp (by decide)).trans ((k607 .rbp (by decide)).trans ((k604 .rbp (by decide)).trans ((k600 .rbp (by decide)).trans ((k594 .rbp (by decide)).trans arg4))))))))))))))),
        ((congrArg (fun b => b.get .r12) k646).trans ((congrArg (fun b => b.get .r12) k643).trans ((k639 .r12 (by decide)).trans ((k634 .r12 (by decide)).trans ((k630 .r12 (by decide)).trans ((k627 .r12 (by decide)).trans ((k623 .r12 (by decide)).trans ((k620 .r12 (by decide)).trans ((k617 .r12 (by decide)).trans ((k614 .r12 (by decide)).trans ((k611 .r12 (by decide)).trans ((k607 .r12 (by decide)).trans ((k604 .r12 (by decide)).trans ((k600 .r12 (by decide)).trans ((k594 .r12 (by decide)).trans arg5))))))))))))))),
        ((congrArg (fun b => b.get .r13) k646).trans ((congrArg (fun b => b.get .r13) k643).trans ((k639 .r13 (by decide)).trans ((k634 .r13 (by decide)).trans ((k630 .r13 (by decide)).trans ((k627 .r13 (by decide)).trans ((k623 .r13 (by decide)).trans ((k620 .r13 (by decide)).trans ((k617 .r13 (by decide)).trans ((k614 .r13 (by decide)).trans ((k611 .r13 (by decide)).trans ((k607 .r13 (by decide)).trans ((k604 .r13 (by decide)).trans ((k600 .r13 (by decide)).trans ((k594 .r13 (by decide)).trans arg6))))))))))))))),
        ((congrArg (fun b => b.get .r14) k646).trans ((congrArg (fun b => b.get .r14) k643).trans ((k639 .r14 (by decide)).trans ((k634 .r14 (by decide)).trans ((k630 .r14 (by decide)).trans ((k627 .r14 (by decide)).trans ((k623 .r14 (by decide)).trans ((k620 .r14 (by decide)).trans ((k617 .r14 (by decide)).trans ((k614 .r14 (by decide)).trans ((k611 .r14 (by decide)).trans ((k607 .r14 (by decide)).trans ((k604 .r14 (by decide)).trans ((k600 .r14 (by decide)).trans ((k594 .r14 (by decide)).trans arg7))))))))))))))),
        ((congrArg (fun b => b.get .r15) k646).trans ((congrArg (fun b => b.get .r15) k643).trans ((k639 .r15 (by decide)).trans ((k634 .r15 (by decide)).trans ((k630 .r15 (by decide)).trans ((k627 .r15 (by decide)).trans ((k623 .r15 (by decide)).trans ((k620 .r15 (by decide)).trans ((k617 .r15 (by decide)).trans ((k614 .r15 (by decide)).trans ((k611 .r15 (by decide)).trans ((k607 .r15 (by decide)).trans ((k604 .r15 (by decide)).trans ((k600 .r15 (by decide)).trans ((k594 .r15 (by decide)).trans arg8))))))))))))))),
        ((congrArg Mem.read m646).trans ((congrArg Mem.read m643).trans ((congrArg Mem.read m639).trans ((congrArg Mem.read m634).trans ((congrArg Mem.read m630).trans ((congrArg Mem.read m627).trans ((congrArg Mem.read m623).trans ((congrArg Mem.read m620).trans ((congrArg Mem.read m617).trans ((congrArg Mem.read m614).trans ((congrArg Mem.read m611).trans ((congrArg Mem.read m607).trans ((congrArg Mem.read m604).trans ((congrArg Mem.read m600).trans ((congrArg Mem.read m594).trans mem)))))))))))))))⟩,
      (p594.join (p600.join (p604.join (p607.join (p611.join (p614.join (p617.join (p620.join (p623.join (p627.join (p630.join (p634.join (p639.join (p643.join p646))))))))))))))⟩

end Lantern.X86_64.BlockRoom

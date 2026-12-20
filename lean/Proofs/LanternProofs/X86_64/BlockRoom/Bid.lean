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

theorem blockBid (ha : admitted e m a) (he : Entry m a) :
    ∀ {s}, a.fork = .gloas → (backend e m a).bid s →
    ∃ t, (if a.bidSize ≤ a.space 104 then (backend e m a).payload t else (backend e m a).failed t) ∧ (backend e m a).segment s t (ticksBid a .x86_64) := by
  intro s652 hb hs
  obtain ⟨h652,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,mem⟩ := hs
  have vb := he.parent hb
  obtain ⟨s656,E652⟩ : ∃ t, t = step i652 s652 := ⟨_,rfl⟩
  have L652 : s652.regs.get .r10 + 120 = addr (a.table+120) := by rw [arg2] <;> exact addrPlus _ 120
  have A652 : accessOf i652 s652 = [⟨false,addr (a.table+120),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i652,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L652
  have p652 := atom ha h652 (op:=i652) rfl (by change 656 ≤ 868;decide) E652 rfl rfl rfl (.read (a.table+120)) A652
  obtain ⟨T652,U652,k652⟩ := i652Write h652.atPc E652
  obtain ⟨h656,m652⟩ := h652.same T652
  have v652 : s656.regs.get .r11 = addr (a.field 120) := by rw [U652,L652,h652.read ha he (he.tableWord 120 (by decide) (by decide)) (he.layout 120 (by decide) (by decide))] <;> rfl
  obtain ⟨s659,E656⟩ : ∃ t, t = step i656 s656 := ⟨_,rfl⟩
  have p656 := atom ha h656 (op:=i656) rfl (by change 659 ≤ 868;decide) E656 rfl rfl rfl .none rfl
  obtain ⟨T656,U656,k656⟩ := i656Write h656.atPc E656
  obtain ⟨h659,m656⟩ := h656.same T656
  have v656 : s659.regs.get .r11 = addr (a.body+a.field 120) := by rw [U656,v652,((k652 .rsi (by decide)).trans arg1),BitVec.add_comm,addrPlus] <;> rfl
  obtain ⟨s662,E659⟩ : ∃ t, t = step i659 s659 := ⟨_,rfl⟩
  have L659 : s659.regs.get .r11 = addr (a.body+a.field 120) := by rw [v656]
  have A659 : accessOf i659 s659 = [⟨false,addr (a.body+a.field 120),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i659,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L659
  have p659 := atom ha h659 (op:=i659) rfl (by change 662 ≤ 868;decide) E659 rfl rfl rfl (.read (a.body+a.field 120)) A659
  obtain ⟨T659,U659,k659⟩ := i659Write h659.atPc E659
  obtain ⟨h662,m659⟩ := h659.same T659
  have v659 : s662.regs.get .r11 = addr (a.bidOffset) := by rw [U659,L659,h659.read ha he (he.bodyWord (p:=a.body+a.field 120) (by omega) (by have := vb.field;omega) (by have := he.bodyAligned;have := vb.aligned;omega)) (vb.offset)] <;> rfl
  obtain ⟨s665,E662⟩ : ∃ t, t = step i662 s662 := ⟨_,rfl⟩
  have p662 := atom ha h662 (op:=i662) rfl (by change 665 ≤ 868;decide) E662 rfl rfl rfl .none rfl
  obtain ⟨T662,U662,k662⟩ := i662Write h662.atPc E662
  obtain ⟨h665,m662⟩ := h662.same T662
  have v662 : s665.regs.get .r11 = addr (a.signed) := by rw [U662,v659,((k659 .rsi (by decide)).trans ((k656 .rsi (by decide)).trans ((k652 .rsi (by decide)).trans arg1))),BitVec.add_comm,addrPlus] <;> rfl
  obtain ⟨s669,E665⟩ : ∃ t, t = step i665 s665 := ⟨_,rfl⟩
  have L665 : s665.regs.get .r11 + 8 = addr (a.signed+8) := by rw [v662] <;> exact addrPlus _ 8
  have A665 : accessOf i665 s665 = [⟨false,addr (a.signed+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i665,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L665
  have p665 := atom ha h665 (op:=i665) rfl (by change 669 ≤ 868;decide) E665 rfl rfl rfl (.read (a.signed+8)) A665
  obtain ⟨T665,U665,k665⟩ := i665Write h665.atPc E665
  obtain ⟨h669,m665⟩ := h665.same T665
  have v665 : s669.regs.get .rcx = addr (a.messageOffset) := by rw [U665,L665,h665.read ha he (he.bodyWord (p:=a.signed+8) (by unfold Args.signed;omega) (by have := vb.signedFit;unfold Args.signed;omega) (by have := he.bodyAligned;have := vb.signedAligned;unfold Args.signed;omega)) (vb.message)] <;> rfl
  obtain ⟨s672,E669⟩ : ∃ t, t = step i669 s669 := ⟨_,rfl⟩
  have p669 := atom ha h669 (op:=i669) rfl (by change 672 ≤ 868;decide) E669 rfl rfl rfl .none rfl
  obtain ⟨T669,U669,k669⟩ := i669Write h669.atPc E669
  obtain ⟨h672,m669⟩ := h669.same T669
  have v669 : s672.regs.get .r11 = addr (a.message) := by rw [U669,((k665 .r11 (by decide)).trans v662),v665,addrPlus] <;> rfl
  obtain ⟨s675,E672⟩ : ∃ t, t = step i672 s672 := ⟨_,rfl⟩
  have L672 : s672.regs.get .r11 = addr (a.message) := by rw [v669]
  have A672 : accessOf i672 s672 = [⟨false,addr (a.message),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i672,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L672
  have p672 := atom ha h672 (op:=i672) rfl (by change 675 ≤ 868;decide) E672 rfl rfl rfl (.read (a.message)) A672
  obtain ⟨T672,U672,k672⟩ := i672Write h672.atPc E672
  obtain ⟨h675,m672⟩ := h672.same T672
  have v672 : s675.regs.get .r11 = addr (a.bidSize) := by rw [U672,L672,h672.read ha he (he.bodyWord (p:=a.message) (by unfold Args.message Args.signed;omega) (by have := vb.messageFit;unfold Args.message Args.signed;omega) (by have := he.bodyAligned;have := vb.signedAligned;have := vb.messageAligned;unfold Args.message Args.signed;omega)) (vb.size)] <;> rfl
  obtain ⟨s679,E675⟩ : ∃ t, t = step i675 s675 := ⟨_,rfl⟩
  have L675 : s675.regs.get .r10 + 104 = addr (a.table+104) := by rw [((k672 .r10 (by decide)).trans ((k669 .r10 (by decide)).trans ((k665 .r10 (by decide)).trans ((k662 .r10 (by decide)).trans ((k659 .r10 (by decide)).trans ((k656 .r10 (by decide)).trans ((k652 .r10 (by decide)).trans arg2)))))))] <;> exact addrPlus _ 104
  have A675 : accessOf i675 s675 = [⟨false,addr (a.table+104),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i675,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L675
  have p675 := atom ha h675 (op:=i675) rfl (by change 679 ≤ 868;decide) E675 rfl rfl rfl (.read (a.table+104)) A675
  obtain ⟨T675,U675,k675⟩ := i675Write h675.atPc E675
  obtain ⟨h679,m675⟩ := h675.same T675
  have v675 : s679.regs.get .rcx = addr (a.field 104) := by rw [U675,L675,h675.read ha he (he.tableWord 104 (by decide) (by decide)) (he.layout 104 (by decide) (by decide))] <;> rfl
  obtain ⟨s682,E679⟩ : ∃ t, t = step i679 s679 := ⟨_,rfl⟩
  have p679 := atom ha h679 (op:=i679) rfl (by change 682 ≤ 868;decide) E679 rfl rfl rfl .none rfl
  obtain ⟨T679,U679,k679⟩ := i679Write h679.atPc E679
  obtain ⟨h682,m679⟩ := h679.same T679
  have v679 : s682.regs.get .rcx = addr (a.slot 104) := by rw [U679,v675,((k675 .rdi (by decide)).trans ((k672 .rdi (by decide)).trans ((k669 .rdi (by decide)).trans ((k665 .rdi (by decide)).trans ((k662 .rdi (by decide)).trans ((k659 .rdi (by decide)).trans ((k656 .rdi (by decide)).trans ((k652 .rdi (by decide)).trans arg0)))))))),BitVec.add_comm,addrPlus] <;> rfl
  obtain ⟨s686,E682⟩ : ∃ t, t = step i682 s682 := ⟨_,rfl⟩
  have L682 : s682.regs.get .r10 + 112 = addr (a.table+112) := by rw [((k679 .r10 (by decide)).trans ((k675 .r10 (by decide)).trans ((k672 .r10 (by decide)).trans ((k669 .r10 (by decide)).trans ((k665 .r10 (by decide)).trans ((k662 .r10 (by decide)).trans ((k659 .r10 (by decide)).trans ((k656 .r10 (by decide)).trans ((k652 .r10 (by decide)).trans arg2)))))))))] <;> exact addrPlus _ 112
  have A682 : accessOf i682 s682 = [⟨false,addr (a.table+112),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i682,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L682
  have p682 := atom ha h682 (op:=i682) rfl (by change 686 ≤ 868;decide) E682 rfl rfl rfl (.read (a.table+112)) A682
  obtain ⟨T682,U682,k682⟩ := i682Write h682.atPc E682
  obtain ⟨h686,m682⟩ := h682.same T682
  have v682 : s686.regs.get .rdx = addr (a.field 112) := by rw [U682,L682,h682.read ha he (he.tableWord 112 (by decide) (by decide)) (he.layout 112 (by decide) (by decide))] <;> rfl
  obtain ⟨s689,E686⟩ : ∃ t, t = step i686 s686 := ⟨_,rfl⟩
  have p686 := atom ha h686 (op:=i686) rfl (by change 689 ≤ 868;decide) E686 rfl rfl rfl .none rfl
  obtain ⟨T686,U686,k686⟩ := i686Write h686.atPc E686
  obtain ⟨h689,m686⟩ := h686.same T686
  have v686 : s689.regs.get .rdx = addr (a.slot 112) := by rw [U686,v682,((k682 .rdi (by decide)).trans ((k679 .rdi (by decide)).trans ((k675 .rdi (by decide)).trans ((k672 .rdi (by decide)).trans ((k669 .rdi (by decide)).trans ((k665 .rdi (by decide)).trans ((k662 .rdi (by decide)).trans ((k659 .rdi (by decide)).trans ((k656 .rdi (by decide)).trans ((k652 .rdi (by decide)).trans arg0)))))))))),BitVec.add_comm,addrPlus] <;> rfl
  obtain ⟨s692,E689⟩ : ∃ t, t = step i689 s689 := ⟨_,rfl⟩
  have L689 : s689.regs.get .rdx = addr (a.slot 112) := by rw [v686]
  have A689 : accessOf i689 s689 = [⟨false,addr (a.slot 112),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i689,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L689
  have p689 := atom ha h689 (op:=i689) rfl (by change 692 ≤ 868;decide) E689 rfl rfl rfl (.read (a.slot 112)) A689
  obtain ⟨T689,U689,k689⟩ := i689Write h689.atPc E689
  obtain ⟨h692,m689⟩ := h689.same T689
  have v689 : s692.regs.get .rdx = addr (a.first 112) := by rw [U689,L689,h689.read ha he (vb.last.word he) (vb.last.value)] <;> rfl
  obtain ⟨s695,E692⟩ : ∃ t, t = step i692 s692 := ⟨_,rfl⟩
  have L692 : s692.regs.get .rcx = addr (a.slot 104) := by rw [((k689 .rcx (by decide)).trans ((k686 .rcx (by decide)).trans ((k682 .rcx (by decide)).trans v679)))]
  have A692 : accessOf i692 s692 = [⟨false,addr (a.slot 104),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i692,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L692
  have p692 := atom ha h692 (op:=i692) rfl (by change 695 ≤ 868;decide) E692 rfl rfl rfl (.read (a.slot 104)) A692
  obtain ⟨T692,U692,k692⟩ := i692Write h692.atPc E692
  obtain ⟨h695,m692⟩ := h692.same T692
  have v692 : s695.regs.get .rax = addr (a.first 104) := by rw [U692,L692,h692.read ha he (vb.payments.stop.word he) (vb.payments.stop.value)] <;> rfl
  obtain ⟨s698,E695⟩ : ∃ t, t = step i695 s695 := ⟨_,rfl⟩
  have p695 := atom ha h695 (op:=i695) rfl (by change 698 ≤ 868;decide) E695 rfl rfl rfl .none rfl
  obtain ⟨T695,U695,k695⟩ := i695Write h695.atPc E695
  obtain ⟨h698,m695⟩ := h695.same T695
  have v695 : s698.regs.get .rdx = addr (a.space 104) := by rw [U695,((k692 .rdx (by decide)).trans v689),v692,addrMinus (vb.ordered)] <;> rfl
  obtain ⟨s701,E698⟩ : ∃ t, t = step i698 s698 := ⟨_,rfl⟩
  have p698 := atom ha h698 (op:=i698) rfl (by change 701 ≤ 868;decide) E698 rfl rfl rfl .none rfl
  obtain ⟨T698,F698,k698⟩ := i698Write h698.atPc E698
  obtain ⟨h701,m698⟩ := h698.same T698
  by_cases ok : a.bidSize ≤ a.space 104
  · simp only [ite_eq_left ok]
    obtain ⟨s707,E701⟩ : ∃ t, t = step i701 s701 := ⟨_,rfl⟩
    have p701 := atom ha h701 (op:=i701) rfl (by change 707 ≤ 868;decide) E701 rfl rfl rfl .none rfl
    have flag701 : Cc.eval .b s701.flags = false := by
      rw [F698,v695,((k695 .r11 (by decide)).trans ((k692 .r11 (by decide)).trans ((k689 .r11 (by decide)).trans ((k686 .r11 (by decide)).trans ((k682 .r11 (by decide)).trans ((k679 .r11 (by decide)).trans ((k675 .r11 (by decide)).trans v672))))))),below _ _ (show a.space 104 < cap from Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_of_le_of_lt vb.last.inside he.extentLt)) (show a.bidSize < cap by rw [← vb.size];exact SaturatingSub.u64At_lt _ _)];exact decide_eq_false (Nat.not_lt.mpr ok)
    obtain ⟨T701,k701,_⟩ := jump701 ha h701.atPc h701.guard E701 false flag701
    obtain ⟨h707,m701⟩ := h701.same T701
    exact ⟨s707,⟨h707,
        ((congrArg (fun b => b.get .rdi) k701).trans ((congrArg (fun b => b.get .rdi) k698).trans ((k695 .rdi (by decide)).trans ((k692 .rdi (by decide)).trans ((k689 .rdi (by decide)).trans ((k686 .rdi (by decide)).trans ((k682 .rdi (by decide)).trans ((k679 .rdi (by decide)).trans ((k675 .rdi (by decide)).trans ((k672 .rdi (by decide)).trans ((k669 .rdi (by decide)).trans ((k665 .rdi (by decide)).trans ((k662 .rdi (by decide)).trans ((k659 .rdi (by decide)).trans ((k656 .rdi (by decide)).trans ((k652 .rdi (by decide)).trans arg0)))))))))))))))),
        ((congrArg (fun b => b.get .r10) k701).trans ((congrArg (fun b => b.get .r10) k698).trans ((k695 .r10 (by decide)).trans ((k692 .r10 (by decide)).trans ((k689 .r10 (by decide)).trans ((k686 .r10 (by decide)).trans ((k682 .r10 (by decide)).trans ((k679 .r10 (by decide)).trans ((k675 .r10 (by decide)).trans ((k672 .r10 (by decide)).trans ((k669 .r10 (by decide)).trans ((k665 .r10 (by decide)).trans ((k662 .r10 (by decide)).trans ((k659 .r10 (by decide)).trans ((k656 .r10 (by decide)).trans ((k652 .r10 (by decide)).trans arg2)))))))))))))))),
        ((congrArg (fun b => b.get .rbx) k701).trans ((congrArg (fun b => b.get .rbx) k698).trans ((k695 .rbx (by decide)).trans ((k692 .rbx (by decide)).trans ((k689 .rbx (by decide)).trans ((k686 .rbx (by decide)).trans ((k682 .rbx (by decide)).trans ((k679 .rbx (by decide)).trans ((k675 .rbx (by decide)).trans ((k672 .rbx (by decide)).trans ((k669 .rbx (by decide)).trans ((k665 .rbx (by decide)).trans ((k662 .rbx (by decide)).trans ((k659 .rbx (by decide)).trans ((k656 .rbx (by decide)).trans ((k652 .rbx (by decide)).trans arg3)))))))))))))))),
        ((congrArg (fun b => b.get .rbp) k701).trans ((congrArg (fun b => b.get .rbp) k698).trans ((k695 .rbp (by decide)).trans ((k692 .rbp (by decide)).trans ((k689 .rbp (by decide)).trans ((k686 .rbp (by decide)).trans ((k682 .rbp (by decide)).trans ((k679 .rbp (by decide)).trans ((k675 .rbp (by decide)).trans ((k672 .rbp (by decide)).trans ((k669 .rbp (by decide)).trans ((k665 .rbp (by decide)).trans ((k662 .rbp (by decide)).trans ((k659 .rbp (by decide)).trans ((k656 .rbp (by decide)).trans ((k652 .rbp (by decide)).trans arg4)))))))))))))))),
        ((congrArg (fun b => b.get .r12) k701).trans ((congrArg (fun b => b.get .r12) k698).trans ((k695 .r12 (by decide)).trans ((k692 .r12 (by decide)).trans ((k689 .r12 (by decide)).trans ((k686 .r12 (by decide)).trans ((k682 .r12 (by decide)).trans ((k679 .r12 (by decide)).trans ((k675 .r12 (by decide)).trans ((k672 .r12 (by decide)).trans ((k669 .r12 (by decide)).trans ((k665 .r12 (by decide)).trans ((k662 .r12 (by decide)).trans ((k659 .r12 (by decide)).trans ((k656 .r12 (by decide)).trans ((k652 .r12 (by decide)).trans arg5)))))))))))))))),
        ((congrArg (fun b => b.get .r13) k701).trans ((congrArg (fun b => b.get .r13) k698).trans ((k695 .r13 (by decide)).trans ((k692 .r13 (by decide)).trans ((k689 .r13 (by decide)).trans ((k686 .r13 (by decide)).trans ((k682 .r13 (by decide)).trans ((k679 .r13 (by decide)).trans ((k675 .r13 (by decide)).trans ((k672 .r13 (by decide)).trans ((k669 .r13 (by decide)).trans ((k665 .r13 (by decide)).trans ((k662 .r13 (by decide)).trans ((k659 .r13 (by decide)).trans ((k656 .r13 (by decide)).trans ((k652 .r13 (by decide)).trans arg6)))))))))))))))),
        ((congrArg (fun b => b.get .r14) k701).trans ((congrArg (fun b => b.get .r14) k698).trans ((k695 .r14 (by decide)).trans ((k692 .r14 (by decide)).trans ((k689 .r14 (by decide)).trans ((k686 .r14 (by decide)).trans ((k682 .r14 (by decide)).trans ((k679 .r14 (by decide)).trans ((k675 .r14 (by decide)).trans ((k672 .r14 (by decide)).trans ((k669 .r14 (by decide)).trans ((k665 .r14 (by decide)).trans ((k662 .r14 (by decide)).trans ((k659 .r14 (by decide)).trans ((k656 .r14 (by decide)).trans ((k652 .r14 (by decide)).trans arg7)))))))))))))))),
        ((congrArg (fun b => b.get .r15) k701).trans ((congrArg (fun b => b.get .r15) k698).trans ((k695 .r15 (by decide)).trans ((k692 .r15 (by decide)).trans ((k689 .r15 (by decide)).trans ((k686 .r15 (by decide)).trans ((k682 .r15 (by decide)).trans ((k679 .r15 (by decide)).trans ((k675 .r15 (by decide)).trans ((k672 .r15 (by decide)).trans ((k669 .r15 (by decide)).trans ((k665 .r15 (by decide)).trans ((k662 .r15 (by decide)).trans ((k659 .r15 (by decide)).trans ((k656 .r15 (by decide)).trans ((k652 .r15 (by decide)).trans arg8)))))))))))))))),
        ((congrArg Mem.read m701).trans ((congrArg Mem.read m698).trans ((congrArg Mem.read m695).trans ((congrArg Mem.read m692).trans ((congrArg Mem.read m689).trans ((congrArg Mem.read m686).trans ((congrArg Mem.read m682).trans ((congrArg Mem.read m679).trans ((congrArg Mem.read m675).trans ((congrArg Mem.read m672).trans ((congrArg Mem.read m669).trans ((congrArg Mem.read m665).trans ((congrArg Mem.read m662).trans ((congrArg Mem.read m659).trans ((congrArg Mem.read m656).trans ((congrArg Mem.read m652).trans mem))))))))))))))))⟩,
      (p652.join (p656.join (p659.join (p662.join (p665.join (p669.join (p672.join (p675.join (p679.join (p682.join (p686.join (p689.join (p692.join (p695.join (p698.join p701)))))))))))))))⟩
  · simp only [ite_eq_right ok]
    obtain ⟨s862,E701⟩ : ∃ t, t = step i701 s701 := ⟨_,rfl⟩
    have p701 := atom ha h701 (op:=i701) rfl (by change 707 ≤ 868;decide) E701 rfl rfl rfl .none rfl
    have flag701 : Cc.eval .b s701.flags = true := by
      rw [F698,v695,((k695 .r11 (by decide)).trans ((k692 .r11 (by decide)).trans ((k689 .r11 (by decide)).trans ((k686 .r11 (by decide)).trans ((k682 .r11 (by decide)).trans ((k679 .r11 (by decide)).trans ((k675 .r11 (by decide)).trans v672))))))),below _ _ (show a.space 104 < cap from Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_of_le_of_lt vb.last.inside he.extentLt)) (show a.bidSize < cap by rw [← vb.size];exact SaturatingSub.u64At_lt _ _)];exact decide_eq_true (Nat.lt_of_not_le ok)
    obtain ⟨T701,k701,_⟩ := jump701 ha h701.atPc h701.guard E701 true flag701
    obtain ⟨h862,m701⟩ := h701.same T701
    exact ⟨s862,⟨h862,
        ((congrArg (fun b => b.get .rbx) k701).trans ((congrArg (fun b => b.get .rbx) k698).trans ((k695 .rbx (by decide)).trans ((k692 .rbx (by decide)).trans ((k689 .rbx (by decide)).trans ((k686 .rbx (by decide)).trans ((k682 .rbx (by decide)).trans ((k679 .rbx (by decide)).trans ((k675 .rbx (by decide)).trans ((k672 .rbx (by decide)).trans ((k669 .rbx (by decide)).trans ((k665 .rbx (by decide)).trans ((k662 .rbx (by decide)).trans ((k659 .rbx (by decide)).trans ((k656 .rbx (by decide)).trans ((k652 .rbx (by decide)).trans arg3)))))))))))))))),
        ((congrArg (fun b => b.get .rbp) k701).trans ((congrArg (fun b => b.get .rbp) k698).trans ((k695 .rbp (by decide)).trans ((k692 .rbp (by decide)).trans ((k689 .rbp (by decide)).trans ((k686 .rbp (by decide)).trans ((k682 .rbp (by decide)).trans ((k679 .rbp (by decide)).trans ((k675 .rbp (by decide)).trans ((k672 .rbp (by decide)).trans ((k669 .rbp (by decide)).trans ((k665 .rbp (by decide)).trans ((k662 .rbp (by decide)).trans ((k659 .rbp (by decide)).trans ((k656 .rbp (by decide)).trans ((k652 .rbp (by decide)).trans arg4)))))))))))))))),
        ((congrArg (fun b => b.get .r12) k701).trans ((congrArg (fun b => b.get .r12) k698).trans ((k695 .r12 (by decide)).trans ((k692 .r12 (by decide)).trans ((k689 .r12 (by decide)).trans ((k686 .r12 (by decide)).trans ((k682 .r12 (by decide)).trans ((k679 .r12 (by decide)).trans ((k675 .r12 (by decide)).trans ((k672 .r12 (by decide)).trans ((k669 .r12 (by decide)).trans ((k665 .r12 (by decide)).trans ((k662 .r12 (by decide)).trans ((k659 .r12 (by decide)).trans ((k656 .r12 (by decide)).trans ((k652 .r12 (by decide)).trans arg5)))))))))))))))),
        ((congrArg (fun b => b.get .r13) k701).trans ((congrArg (fun b => b.get .r13) k698).trans ((k695 .r13 (by decide)).trans ((k692 .r13 (by decide)).trans ((k689 .r13 (by decide)).trans ((k686 .r13 (by decide)).trans ((k682 .r13 (by decide)).trans ((k679 .r13 (by decide)).trans ((k675 .r13 (by decide)).trans ((k672 .r13 (by decide)).trans ((k669 .r13 (by decide)).trans ((k665 .r13 (by decide)).trans ((k662 .r13 (by decide)).trans ((k659 .r13 (by decide)).trans ((k656 .r13 (by decide)).trans ((k652 .r13 (by decide)).trans arg6)))))))))))))))),
        ((congrArg (fun b => b.get .r14) k701).trans ((congrArg (fun b => b.get .r14) k698).trans ((k695 .r14 (by decide)).trans ((k692 .r14 (by decide)).trans ((k689 .r14 (by decide)).trans ((k686 .r14 (by decide)).trans ((k682 .r14 (by decide)).trans ((k679 .r14 (by decide)).trans ((k675 .r14 (by decide)).trans ((k672 .r14 (by decide)).trans ((k669 .r14 (by decide)).trans ((k665 .r14 (by decide)).trans ((k662 .r14 (by decide)).trans ((k659 .r14 (by decide)).trans ((k656 .r14 (by decide)).trans ((k652 .r14 (by decide)).trans arg7)))))))))))))))),
        ((congrArg (fun b => b.get .r15) k701).trans ((congrArg (fun b => b.get .r15) k698).trans ((k695 .r15 (by decide)).trans ((k692 .r15 (by decide)).trans ((k689 .r15 (by decide)).trans ((k686 .r15 (by decide)).trans ((k682 .r15 (by decide)).trans ((k679 .r15 (by decide)).trans ((k675 .r15 (by decide)).trans ((k672 .r15 (by decide)).trans ((k669 .r15 (by decide)).trans ((k665 .r15 (by decide)).trans ((k662 .r15 (by decide)).trans ((k659 .r15 (by decide)).trans ((k656 .r15 (by decide)).trans ((k652 .r15 (by decide)).trans arg8)))))))))))))))),
        ((congrArg Mem.read m701).trans ((congrArg Mem.read m698).trans ((congrArg Mem.read m695).trans ((congrArg Mem.read m692).trans ((congrArg Mem.read m689).trans ((congrArg Mem.read m686).trans ((congrArg Mem.read m682).trans ((congrArg Mem.read m679).trans ((congrArg Mem.read m675).trans ((congrArg Mem.read m672).trans ((congrArg Mem.read m669).trans ((congrArg Mem.read m665).trans ((congrArg Mem.read m662).trans ((congrArg Mem.read m659).trans ((congrArg Mem.read m656).trans ((congrArg Mem.read m652).trans mem))))))))))))))))⟩,
      (p652.join (p656.join (p659.join (p662.join (p665.join (p669.join (p672.join (p675.join (p679.join (p682.join (p686.join (p689.join (p692.join (p695.join (p698.join p701)))))))))))))))⟩

end Lantern.X86_64.BlockRoom

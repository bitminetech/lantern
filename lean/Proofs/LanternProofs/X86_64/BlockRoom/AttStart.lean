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

theorem blockAttStart (ha : admitted e m a) (he : Entry m a) :
    ∀ {s}, a.fork = .phase0 → (backend e m a).attStart s →
    ∃ t, (backend e m a).oldTest (a.state+a.first 24) a.prior.length (a.space 24) t ∧ (backend e m a).segment s t (ticksAttStart a .x86_64) := by
  intro s737 hp hs
  obtain ⟨h737,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,mem⟩ := hs
  have vr := he.registry (phaseLegacy a hp)
  have vn := vr.prior hp
  obtain ⟨s744,E737⟩ : ∃ t, t = step i737 s737 := ⟨_,rfl⟩
  have L737 : s737.regs.get .rsi + 248 = addr (a.body+248) := by rw [arg1] <;> exact addrPlus _ 248
  have A737 : accessOf i737 s737 = [⟨false,addr (a.body+248),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i737,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L737
  have p737 := atom ha h737 (op:=i737) rfl (by change 744 ≤ 868;decide) E737 rfl rfl rfl (.read (a.body+248)) A737
  obtain ⟨T737,U737,k737⟩ := i737Write h737.atPc E737
  obtain ⟨h744,m737⟩ := h737.same T737
  have v737 : s744.regs.get .r11 = addr (a.growth.attestations) := by rw [U737,L737,h737.read ha he (he.bodyWord (p:=a.body+248) (by omega) (by have := he.bodyHeader;omega) (by have := he.bodyAligned;omega)) (vr.attestations hp)] <;> rfl
  obtain ⟨s749,E744⟩ : ∃ t, t = step i744 s744 := ⟨_,rfl⟩
  have p744 := atom ha h744 (op:=i744) rfl (by change 749 ≤ 868;decide) E744 rfl rfl rfl .none rfl
  obtain ⟨T744,U744,k744⟩ := i744Write h744.atPc E744
  obtain ⟨h749,m744⟩ := h744.same T744
  have v744 : s749.regs.get .rcx = addr (424) := by rw [U744] <;> rfl
  obtain ⟨s753,E749⟩ : ∃ t, t = step i749 s749 := ⟨_,rfl⟩
  have p749 := atom ha h749 (op:=i749) rfl (by change 753 ≤ 868;decide) E749 rfl rfl rfl .none rfl
  obtain ⟨T749,U749,k749⟩ := i749Write h749.atPc E749
  obtain ⟨h753,m749⟩ := h749.same T749
  have v749 : s753.regs.get .r11 = addr (a.attBytes) := by rw [U749,((k744 .r11 (by decide)).trans v737),v744,addrMul,← attStride] <;> rfl
  obtain ⟨s757,E753⟩ : ∃ t, t = step i753 s753 := ⟨_,rfl⟩
  have L753 : s753.regs.get .r10 + 24 = addr (a.table+24) := by rw [((k749 .r10 (by decide)).trans ((k744 .r10 (by decide)).trans ((k737 .r10 (by decide)).trans arg2)))] <;> exact addrPlus _ 24
  have A753 : accessOf i753 s753 = [⟨false,addr (a.table+24),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i753,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L753
  have p753 := atom ha h753 (op:=i753) rfl (by change 757 ≤ 868;decide) E753 rfl rfl rfl (.read (a.table+24)) A753
  obtain ⟨T753,U753,k753⟩ := i753Write h753.atPc E753
  obtain ⟨h757,m753⟩ := h753.same T753
  have v753 : s757.regs.get .rcx = addr (a.field 24) := by rw [U753,L753,h753.read ha he (he.tableWord 24 (by decide) (by decide)) (he.layout 24 (by decide) (by decide))] <;> rfl
  obtain ⟨s760,E757⟩ : ∃ t, t = step i757 s757 := ⟨_,rfl⟩
  have p757 := atom ha h757 (op:=i757) rfl (by change 760 ≤ 868;decide) E757 rfl rfl rfl .none rfl
  obtain ⟨T757,U757,k757⟩ := i757Write h757.atPc E757
  obtain ⟨h760,m757⟩ := h757.same T757
  have v757 : s760.regs.get .rcx = addr (a.slot 24) := by rw [U757,v753,((k753 .rdi (by decide)).trans ((k749 .rdi (by decide)).trans ((k744 .rdi (by decide)).trans ((k737 .rdi (by decide)).trans arg0)))),BitVec.add_comm,addrPlus] <;> rfl
  obtain ⟨s764,E760⟩ : ∃ t, t = step i760 s760 := ⟨_,rfl⟩
  have L760 : s760.regs.get .r10 + 32 = addr (a.table+32) := by rw [((k757 .r10 (by decide)).trans ((k753 .r10 (by decide)).trans ((k749 .r10 (by decide)).trans ((k744 .r10 (by decide)).trans ((k737 .r10 (by decide)).trans arg2)))))] <;> exact addrPlus _ 32
  have A760 : accessOf i760 s760 = [⟨false,addr (a.table+32),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i760,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L760
  have p760 := atom ha h760 (op:=i760) rfl (by change 764 ≤ 868;decide) E760 rfl rfl rfl (.read (a.table+32)) A760
  obtain ⟨T760,U760,k760⟩ := i760Write h760.atPc E760
  obtain ⟨h764,m760⟩ := h760.same T760
  have v760 : s764.regs.get .rdx = addr (a.field 32) := by rw [U760,L760,h760.read ha he (he.tableWord 32 (by decide) (by decide)) (he.layout 32 (by decide) (by decide))] <;> rfl
  obtain ⟨s767,E764⟩ : ∃ t, t = step i764 s764 := ⟨_,rfl⟩
  have p764 := atom ha h764 (op:=i764) rfl (by change 767 ≤ 868;decide) E764 rfl rfl rfl .none rfl
  obtain ⟨T764,U764,k764⟩ := i764Write h764.atPc E764
  obtain ⟨h767,m764⟩ := h764.same T764
  have v764 : s767.regs.get .rdx = addr (a.slot 32) := by rw [U764,v760,((k760 .rdi (by decide)).trans ((k757 .rdi (by decide)).trans ((k753 .rdi (by decide)).trans ((k749 .rdi (by decide)).trans ((k744 .rdi (by decide)).trans ((k737 .rdi (by decide)).trans arg0)))))),BitVec.add_comm,addrPlus] <;> rfl
  obtain ⟨s770,E767⟩ : ∃ t, t = step i767 s767 := ⟨_,rfl⟩
  have L767 : s767.regs.get .rdx = addr (a.slot 32) := by rw [v764]
  have A767 : accessOf i767 s767 = [⟨false,addr (a.slot 32),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i767,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L767
  have p767 := atom ha h767 (op:=i767) rfl (by change 770 ≤ 868;decide) E767 rfl rfl rfl (.read (a.slot 32)) A767
  obtain ⟨T767,U767,k767⟩ := i767Write h767.atPc E767
  obtain ⟨h770,m767⟩ := h767.same T767
  have v767 : s770.regs.get .rdx = addr (a.first 32) := by rw [U767,L767,h767.read ha he ((vr.current hp).start.word he) ((vr.current hp).start.value)] <;> rfl
  obtain ⟨s773,E770⟩ : ∃ t, t = step i770 s770 := ⟨_,rfl⟩
  have L770 : s770.regs.get .rcx = addr (a.slot 24) := by rw [((k767 .rcx (by decide)).trans ((k764 .rcx (by decide)).trans ((k760 .rcx (by decide)).trans v757)))]
  have A770 : accessOf i770 s770 = [⟨false,addr (a.slot 24),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i770,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L770
  have p770 := atom ha h770 (op:=i770) rfl (by change 773 ≤ 868;decide) E770 rfl rfl rfl (.read (a.slot 24)) A770
  obtain ⟨T770,U770,k770⟩ := i770Write h770.atPc E770
  obtain ⟨h773,m770⟩ := h770.same T770
  have v770 : s773.regs.get .rax = addr (a.first 24) := by rw [U770,L770,h770.read ha he (vn.start.word he) (vn.start.value)] <;> rfl
  obtain ⟨s776,E773⟩ : ∃ t, t = step i773 s773 := ⟨_,rfl⟩
  have p773 := atom ha h773 (op:=i773) rfl (by change 776 ≤ 868;decide) E773 rfl rfl rfl .none rfl
  obtain ⟨T773,U773,k773⟩ := i773Write h773.atPc E773
  obtain ⟨h776,m773⟩ := h773.same T773
  have v773 : s776.regs.get .rdx = addr (a.space 24) := by rw [U773,((k770 .rdx (by decide)).trans v767),v770,addrMinus (Nat.le_trans (Nat.le_add_right _ _) vn.live)] <;> rfl
  obtain ⟨s780,E776⟩ : ∃ t, t = step i776 s776 := ⟨_,rfl⟩
  have L776 : s776.regs.get .rcx + 8 = addr (a.slot 24+8) := by rw [((k773 .rcx (by decide)).trans ((k770 .rcx (by decide)).trans ((k767 .rcx (by decide)).trans ((k764 .rcx (by decide)).trans ((k760 .rcx (by decide)).trans v757)))))] <;> exact addrPlus _ 8
  have A776 : accessOf i776 s776 = [⟨false,addr (a.slot 24+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i776,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L776
  have p776 := atom ha h776 (op:=i776) rfl (by change 780 ≤ 868;decide) E776 rfl rfl rfl (.read (a.slot 24+8)) A776
  obtain ⟨T776,U776,k776⟩ := i776Write h776.atPc E776
  obtain ⟨h780,m776⟩ := h776.same T776
  have v776 : s780.regs.get .r9 = addr (a.prior.length) := by rw [U776,L776,h776.read ha he (vn.word he) (vn.count)] <;> rfl
  obtain ⟨s783,E780⟩ : ∃ t, t = step i780 s780 := ⟨_,rfl⟩
  have p780 := atom ha h780 (op:=i780) rfl (by change 783 ≤ 868;decide) E780 rfl rfl rfl .none rfl
  obtain ⟨T780,U780,k780⟩ := i780Write h780.atPc E780
  obtain ⟨h783,m780⟩ := h780.same T780
  have v780 : s783.regs.get .rax = addr (a.state+a.first 24) := by rw [U780,((k776 .rax (by decide)).trans ((k773 .rax (by decide)).trans v770)),((k776 .rdi (by decide)).trans ((k773 .rdi (by decide)).trans ((k770 .rdi (by decide)).trans ((k767 .rdi (by decide)).trans ((k764 .rdi (by decide)).trans ((k760 .rdi (by decide)).trans ((k757 .rdi (by decide)).trans ((k753 .rdi (by decide)).trans ((k749 .rdi (by decide)).trans ((k744 .rdi (by decide)).trans ((k737 .rdi (by decide)).trans arg0))))))))))),BitVec.add_comm,addrPlus] <;> rfl
  exact ⟨s783,⟨h783,
      ((k780 .rdi (by decide)).trans ((k776 .rdi (by decide)).trans ((k773 .rdi (by decide)).trans ((k770 .rdi (by decide)).trans ((k767 .rdi (by decide)).trans ((k764 .rdi (by decide)).trans ((k760 .rdi (by decide)).trans ((k757 .rdi (by decide)).trans ((k753 .rdi (by decide)).trans ((k749 .rdi (by decide)).trans ((k744 .rdi (by decide)).trans ((k737 .rdi (by decide)).trans arg0)))))))))))),
      ((k780 .r10 (by decide)).trans ((k776 .r10 (by decide)).trans ((k773 .r10 (by decide)).trans ((k770 .r10 (by decide)).trans ((k767 .r10 (by decide)).trans ((k764 .r10 (by decide)).trans ((k760 .r10 (by decide)).trans ((k757 .r10 (by decide)).trans ((k753 .r10 (by decide)).trans ((k749 .r10 (by decide)).trans ((k744 .r10 (by decide)).trans ((k737 .r10 (by decide)).trans arg2)))))))))))),
      ((k780 .r11 (by decide)).trans ((k776 .r11 (by decide)).trans ((k773 .r11 (by decide)).trans ((k770 .r11 (by decide)).trans ((k767 .r11 (by decide)).trans ((k764 .r11 (by decide)).trans ((k760 .r11 (by decide)).trans ((k757 .r11 (by decide)).trans ((k753 .r11 (by decide)).trans v749))))))))),
      v780,
      ((k780 .r9 (by decide)).trans v776),
      ((k780 .rdx (by decide)).trans ((k776 .rdx (by decide)).trans v773)),
      ((k780 .rbx (by decide)).trans ((k776 .rbx (by decide)).trans ((k773 .rbx (by decide)).trans ((k770 .rbx (by decide)).trans ((k767 .rbx (by decide)).trans ((k764 .rbx (by decide)).trans ((k760 .rbx (by decide)).trans ((k757 .rbx (by decide)).trans ((k753 .rbx (by decide)).trans ((k749 .rbx (by decide)).trans ((k744 .rbx (by decide)).trans ((k737 .rbx (by decide)).trans arg3)))))))))))),
      ((k780 .rbp (by decide)).trans ((k776 .rbp (by decide)).trans ((k773 .rbp (by decide)).trans ((k770 .rbp (by decide)).trans ((k767 .rbp (by decide)).trans ((k764 .rbp (by decide)).trans ((k760 .rbp (by decide)).trans ((k757 .rbp (by decide)).trans ((k753 .rbp (by decide)).trans ((k749 .rbp (by decide)).trans ((k744 .rbp (by decide)).trans ((k737 .rbp (by decide)).trans arg4)))))))))))),
      ((k780 .r12 (by decide)).trans ((k776 .r12 (by decide)).trans ((k773 .r12 (by decide)).trans ((k770 .r12 (by decide)).trans ((k767 .r12 (by decide)).trans ((k764 .r12 (by decide)).trans ((k760 .r12 (by decide)).trans ((k757 .r12 (by decide)).trans ((k753 .r12 (by decide)).trans ((k749 .r12 (by decide)).trans ((k744 .r12 (by decide)).trans ((k737 .r12 (by decide)).trans arg5)))))))))))),
      ((k780 .r13 (by decide)).trans ((k776 .r13 (by decide)).trans ((k773 .r13 (by decide)).trans ((k770 .r13 (by decide)).trans ((k767 .r13 (by decide)).trans ((k764 .r13 (by decide)).trans ((k760 .r13 (by decide)).trans ((k757 .r13 (by decide)).trans ((k753 .r13 (by decide)).trans ((k749 .r13 (by decide)).trans ((k744 .r13 (by decide)).trans ((k737 .r13 (by decide)).trans arg6)))))))))))),
      ((k780 .r14 (by decide)).trans ((k776 .r14 (by decide)).trans ((k773 .r14 (by decide)).trans ((k770 .r14 (by decide)).trans ((k767 .r14 (by decide)).trans ((k764 .r14 (by decide)).trans ((k760 .r14 (by decide)).trans ((k757 .r14 (by decide)).trans ((k753 .r14 (by decide)).trans ((k749 .r14 (by decide)).trans ((k744 .r14 (by decide)).trans ((k737 .r14 (by decide)).trans arg7)))))))))))),
      ((k780 .r15 (by decide)).trans ((k776 .r15 (by decide)).trans ((k773 .r15 (by decide)).trans ((k770 .r15 (by decide)).trans ((k767 .r15 (by decide)).trans ((k764 .r15 (by decide)).trans ((k760 .r15 (by decide)).trans ((k757 .r15 (by decide)).trans ((k753 .r15 (by decide)).trans ((k749 .r15 (by decide)).trans ((k744 .r15 (by decide)).trans ((k737 .r15 (by decide)).trans arg8)))))))))))),
      ((congrArg Mem.read m780).trans ((congrArg Mem.read m776).trans ((congrArg Mem.read m773).trans ((congrArg Mem.read m770).trans ((congrArg Mem.read m767).trans ((congrArg Mem.read m764).trans ((congrArg Mem.read m760).trans ((congrArg Mem.read m757).trans ((congrArg Mem.read m753).trans ((congrArg Mem.read m749).trans ((congrArg Mem.read m744).trans ((congrArg Mem.read m737).trans mem))))))))))))⟩,
    (p737.join (p744.join (p749.join (p753.join (p757.join (p760.join (p764.join (p767.join (p770.join (p773.join (p776.join p780)))))))))))⟩

end Lantern.X86_64.BlockRoom

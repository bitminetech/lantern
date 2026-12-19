import LanternProofs.SlotsRoom
import LanternProofs.X86_64.SlotsRoom.Frame
namespace Lantern.X86_64.SlotsRoom

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.SlotsRoom Lantern.Contract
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

theorem blockBatches (ha : admitted e m a) (he : Entry m a) :
    ∀ {s}, (backend e m a).crossed s → ∃ t, (backend e m a).row 16 a.batches t ∧ (backend e m a).segment s t (Lantern.Reference.SlotsRoom.batches a .x86_64) := by
  intro s52  hs
  obtain ⟨h52,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,arg9,arg10,arg11,arg12,mem⟩ := hs
  obtain ⟨s56,E52⟩ : ∃ t, t = step i52 s52 := ⟨_,rfl⟩
  have L52 : s52.regs.get .r10 + 8 = addr (a.table+8) := by rw [arg2] <;> exact addrPlus _ 8
  have A52 : accessOf i52 s52 = [⟨false,addr (a.table+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i52,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L52
  have p52 := atom ha h52 (op:=i52) rfl (by change 56 ≤ 265;decide) E52 rfl rfl rfl (.read (a.table+8)) A52
  obtain ⟨T52,U52,k52⟩ := i52Write h52.atPc E52
  obtain ⟨h56,m52⟩ := h52.same T52
  have v52 : s56.regs.get .rcx = addr (batchShift a.preset) := by rw [U52,L52,h52.read ha he (he.shiftWord 8 (by decide)) (he.batchEq)] <;> rfl
  have shift56 : Flags.shiftCount .q ((s56.getReg .b .rcx).setWidth 8) = batchShift a.preset := by
    unfold Cpu.getReg;rw [v52];cases a.preset <;> rfl
  obtain ⟨s59,E56⟩ : ∃ t, t = step i56 s56 := ⟨_,rfl⟩
  have p56 := atom ha h56 (op:=i56) rfl (by change 59 ≤ 265;decide) E56 rfl rfl rfl .none rfl
  obtain ⟨T56,U56,k56⟩ := i56Write h56.atPc E56
  obtain ⟨h59,m56⟩ := h56.same T56
  have v56 : s59.regs.get .rsi = addr (a.target/2^(batchShift a.preset)) := by rw [U56,shift56,((k52 .rsi (by decide)).trans arg5),rightShift _ _ he.targetLt] <;> rfl
  have shift59 : Flags.shiftCount .q ((s59.getReg .b .rcx).setWidth 8) = batchShift a.preset := by
    unfold Cpu.getReg;rw [((k56 .rcx (by decide)).trans v52)];cases a.preset <;> rfl
  obtain ⟨s62,E59⟩ : ∃ t, t = step i59 s59 := ⟨_,rfl⟩
  have p59 := atom ha h59 (op:=i59) rfl (by change 62 ≤ 265;decide) E59 rfl rfl rfl .none rfl
  obtain ⟨T59,U59,k59⟩ := i59Write h59.atPc E59
  obtain ⟨h62,m59⟩ := h59.same T59
  have v59 : s62.regs.get .rdx = addr (a.now/2^(batchShift a.preset)) := by rw [U59,shift59,((k56 .rdx (by decide)).trans ((k52 .rdx (by decide)).trans arg6)),rightShift _ _ he.nowLt] <;> rfl
  have hx : a.target/2^(batchShift a.preset) < cap := Nat.lt_of_le_of_lt (Nat.div_le_self ..) he.targetLt
  have hy : a.now/2^(batchShift a.preset) < cap := Nat.lt_of_le_of_lt (Nat.div_le_self ..) he.nowLt
  obtain ⟨s65,E62⟩ : ∃ t, t = step i62 s62 := ⟨_,rfl⟩
  have p62 := atom ha h62 (op:=i62) rfl (by change 65 ≤ 265;decide) E62 rfl rfl rfl .none rfl
  obtain ⟨T62,U62,F62,k62⟩ := i62Write h62.atPc E62
  obtain ⟨h65,m62⟩ := h62.same T62
  have v62 : s65.regs.get .rsi = addr (a.target/2^(batchShift a.preset)) - addr (a.now/2^(batchShift a.preset)) := by rw [U62,((k59 .rsi (by decide)).trans v56),v59] <;> rfl
  by_cases late : past a (batchShift a.preset)
  · simp only [Lantern.Reference.SlotsRoom.batches,correction,ite_eq_left late]
    have eq : a.batches = 0 := (batchSteps a).trans (Nat.sub_eq_zero_of_le (Nat.le_of_lt late))
    obtain ⟨s67,E65⟩ : ∃ t, t = step i65 s65 := ⟨_,rfl⟩
    have p65 := atom ha h65 (op:=i65) rfl (by change 67 ≤ 265;decide) E65 rfl rfl rfl .none rfl
    have flag65 : Cc.eval .ae s65.flags = false := by
      unfold past at late
      change (!Cc.eval .b s65.flags) = _
      rw [F62,((k59 .rsi (by decide)).trans v56),v59,below _ _ hx hy,decide_eq_true late];rfl
    obtain ⟨T65,k65,_⟩ := jump65 ha h65.atPc h65.guard E65 false flag65
    obtain ⟨h67,m65⟩ := h65.same T65
    obtain ⟨s69,E67⟩ : ∃ t, t = step i67 s67 := ⟨_,rfl⟩
    have p67 := atom ha h67 (op:=i67) rfl (by change 69 ≤ 265;decide) E67 rfl rfl rfl .none rfl
    obtain ⟨T67,U67,k67⟩ := i67Write h67.atPc E67
    obtain ⟨h69,m67⟩ := h67.same T67
    have v67 : s69.regs.get .rsi = addr (0) := by rw [U67] <;> rfl
    obtain ⟨s73,E69⟩ : ∃ t, t = step i69 s69 := ⟨_,rfl⟩
    have p69 := atom ha h69 (op:=i69) rfl (by change 73 ≤ 265;decide) E69 rfl rfl rfl .none rfl
    obtain ⟨T69,U69,k69⟩ := i69Write h69.atPc E69
    obtain ⟨h73,m69⟩ := h69.same T69
    have v69 : s73.regs.get .r10 = addr (a.table+16) := by rw [U69,((k67 .r10 (by decide)).trans ((congrArg (fun b => b.get .r10) k65).trans ((k62 .r10 (by decide)).trans ((k59 .r10 (by decide)).trans ((k56 .r10 (by decide)).trans ((k52 .r10 (by decide)).trans arg2))))))] <;> exact addrPlus _ 16
    exact ⟨s73,⟨h73,
        ((k69 .rdi (by decide)).trans ((k67 .rdi (by decide)).trans ((congrArg (fun b => b.get .rdi) k65).trans ((k62 .rdi (by decide)).trans ((k59 .rdi (by decide)).trans ((k56 .rdi (by decide)).trans ((k52 .rdi (by decide)).trans arg0))))))),
        ((k69 .r8 (by decide)).trans ((k67 .r8 (by decide)).trans ((congrArg (fun b => b.get .r8) k65).trans ((k62 .r8 (by decide)).trans ((k59 .r8 (by decide)).trans ((k56 .r8 (by decide)).trans ((k52 .r8 (by decide)).trans arg1))))))),
        v69,
        ((k69 .r9 (by decide)).trans ((k67 .r9 (by decide)).trans ((congrArg (fun b => b.get .r9) k65).trans ((k62 .r9 (by decide)).trans ((k59 .r9 (by decide)).trans ((k56 .r9 (by decide)).trans ((k52 .r9 (by decide)).trans arg3))))))),
        ((k69 .r11 (by decide)).trans ((k67 .r11 (by decide)).trans ((congrArg (fun b => b.get .r11) k65).trans ((k62 .r11 (by decide)).trans ((k59 .r11 (by decide)).trans ((k56 .r11 (by decide)).trans ((k52 .r11 (by decide)).trans arg4))))))),
        ((k69 .rsi (by decide)).trans ((v67).trans (congrArg addr eq.symm))),
        ((k69 .rbx (by decide)).trans ((k67 .rbx (by decide)).trans ((congrArg (fun b => b.get .rbx) k65).trans ((k62 .rbx (by decide)).trans ((k59 .rbx (by decide)).trans ((k56 .rbx (by decide)).trans ((k52 .rbx (by decide)).trans arg7))))))),
        ((k69 .rbp (by decide)).trans ((k67 .rbp (by decide)).trans ((congrArg (fun b => b.get .rbp) k65).trans ((k62 .rbp (by decide)).trans ((k59 .rbp (by decide)).trans ((k56 .rbp (by decide)).trans ((k52 .rbp (by decide)).trans arg8))))))),
        ((k69 .r12 (by decide)).trans ((k67 .r12 (by decide)).trans ((congrArg (fun b => b.get .r12) k65).trans ((k62 .r12 (by decide)).trans ((k59 .r12 (by decide)).trans ((k56 .r12 (by decide)).trans ((k52 .r12 (by decide)).trans arg9))))))),
        ((k69 .r13 (by decide)).trans ((k67 .r13 (by decide)).trans ((congrArg (fun b => b.get .r13) k65).trans ((k62 .r13 (by decide)).trans ((k59 .r13 (by decide)).trans ((k56 .r13 (by decide)).trans ((k52 .r13 (by decide)).trans arg10))))))),
        ((k69 .r14 (by decide)).trans ((k67 .r14 (by decide)).trans ((congrArg (fun b => b.get .r14) k65).trans ((k62 .r14 (by decide)).trans ((k59 .r14 (by decide)).trans ((k56 .r14 (by decide)).trans ((k52 .r14 (by decide)).trans arg11))))))),
        ((k69 .r15 (by decide)).trans ((k67 .r15 (by decide)).trans ((congrArg (fun b => b.get .r15) k65).trans ((k62 .r15 (by decide)).trans ((k59 .r15 (by decide)).trans ((k56 .r15 (by decide)).trans ((k52 .r15 (by decide)).trans arg12))))))),
        ((congrArg Mem.read m69).trans ((congrArg Mem.read m67).trans ((congrArg Mem.read m65).trans ((congrArg Mem.read m62).trans ((congrArg Mem.read m59).trans ((congrArg Mem.read m56).trans ((congrArg Mem.read m52).trans mem)))))))⟩,
      (p52.join (p56.join (p59.join (p62.join (p65.join (p67.join p69))))))⟩
  · simp only [Lantern.Reference.SlotsRoom.batches,correction,ite_eq_right late]
    have le : a.now/2^(batchShift a.preset) ≤ a.target/2^(batchShift a.preset) := Nat.le_of_not_lt late
    obtain ⟨s69,E65⟩ : ∃ t, t = step i65 s65 := ⟨_,rfl⟩
    have p65 := atom ha h65 (op:=i65) rfl (by change 67 ≤ 265;decide) E65 rfl rfl rfl .none rfl
    have flag65 : Cc.eval .ae s65.flags = true := by
      unfold past at late
      change (!Cc.eval .b s65.flags) = _
      rw [F62,((k59 .rsi (by decide)).trans v56),v59,below _ _ hx hy,decide_eq_false late];rfl
    obtain ⟨T65,k65,_⟩ := jump65 ha h65.atPc h65.guard E65 true flag65
    obtain ⟨h69,m65⟩ := h65.same T65
    rw [addrMinus le,← batchSteps a] at v62
    obtain ⟨s73,E69⟩ : ∃ t, t = step i69 s69 := ⟨_,rfl⟩
    have p69 := atom ha h69 (op:=i69) rfl (by change 73 ≤ 265;decide) E69 rfl rfl rfl .none rfl
    obtain ⟨T69,U69,k69⟩ := i69Write h69.atPc E69
    obtain ⟨h73,m69⟩ := h69.same T69
    have v69 : s73.regs.get .r10 = addr (a.table+16) := by rw [U69,((congrArg (fun b => b.get .r10) k65).trans ((k62 .r10 (by decide)).trans ((k59 .r10 (by decide)).trans ((k56 .r10 (by decide)).trans ((k52 .r10 (by decide)).trans arg2)))))] <;> exact addrPlus _ 16
    exact ⟨s73,⟨h73,
        ((k69 .rdi (by decide)).trans ((congrArg (fun b => b.get .rdi) k65).trans ((k62 .rdi (by decide)).trans ((k59 .rdi (by decide)).trans ((k56 .rdi (by decide)).trans ((k52 .rdi (by decide)).trans arg0)))))),
        ((k69 .r8 (by decide)).trans ((congrArg (fun b => b.get .r8) k65).trans ((k62 .r8 (by decide)).trans ((k59 .r8 (by decide)).trans ((k56 .r8 (by decide)).trans ((k52 .r8 (by decide)).trans arg1)))))),
        v69,
        ((k69 .r9 (by decide)).trans ((congrArg (fun b => b.get .r9) k65).trans ((k62 .r9 (by decide)).trans ((k59 .r9 (by decide)).trans ((k56 .r9 (by decide)).trans ((k52 .r9 (by decide)).trans arg3)))))),
        ((k69 .r11 (by decide)).trans ((congrArg (fun b => b.get .r11) k65).trans ((k62 .r11 (by decide)).trans ((k59 .r11 (by decide)).trans ((k56 .r11 (by decide)).trans ((k52 .r11 (by decide)).trans arg4)))))),
        ((k69 .rsi (by decide)).trans ((congrArg (fun b => b.get .rsi) k65).trans v62)),
        ((k69 .rbx (by decide)).trans ((congrArg (fun b => b.get .rbx) k65).trans ((k62 .rbx (by decide)).trans ((k59 .rbx (by decide)).trans ((k56 .rbx (by decide)).trans ((k52 .rbx (by decide)).trans arg7)))))),
        ((k69 .rbp (by decide)).trans ((congrArg (fun b => b.get .rbp) k65).trans ((k62 .rbp (by decide)).trans ((k59 .rbp (by decide)).trans ((k56 .rbp (by decide)).trans ((k52 .rbp (by decide)).trans arg8)))))),
        ((k69 .r12 (by decide)).trans ((congrArg (fun b => b.get .r12) k65).trans ((k62 .r12 (by decide)).trans ((k59 .r12 (by decide)).trans ((k56 .r12 (by decide)).trans ((k52 .r12 (by decide)).trans arg9)))))),
        ((k69 .r13 (by decide)).trans ((congrArg (fun b => b.get .r13) k65).trans ((k62 .r13 (by decide)).trans ((k59 .r13 (by decide)).trans ((k56 .r13 (by decide)).trans ((k52 .r13 (by decide)).trans arg10)))))),
        ((k69 .r14 (by decide)).trans ((congrArg (fun b => b.get .r14) k65).trans ((k62 .r14 (by decide)).trans ((k59 .r14 (by decide)).trans ((k56 .r14 (by decide)).trans ((k52 .r14 (by decide)).trans arg11)))))),
        ((k69 .r15 (by decide)).trans ((congrArg (fun b => b.get .r15) k65).trans ((k62 .r15 (by decide)).trans ((k59 .r15 (by decide)).trans ((k56 .r15 (by decide)).trans ((k52 .r15 (by decide)).trans arg12)))))),
        ((congrArg Mem.read m69).trans ((congrArg Mem.read m65).trans ((congrArg Mem.read m62).trans ((congrArg Mem.read m59).trans ((congrArg Mem.read m56).trans ((congrArg Mem.read m52).trans mem))))))⟩,
      (p52.join (p56.join (p59.join (p62.join (p65.join p69)))))⟩

end Lantern.X86_64.SlotsRoom

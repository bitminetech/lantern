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

theorem blockEpochs (ha : admitted e m a) (he : Entry m a) :
    ∀ {s}, (backend e m a).floorOk s → ∃ t, (backend e m a).crossed t ∧ (backend e m a).segment s t (Lantern.Reference.SlotsRoom.epochs a .x86_64) := by
  intro s22  hs
  obtain ⟨h22,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,arg9,arg10,mem⟩ := hs
  obtain ⟨s25,E22⟩ : ∃ t, t = step i22 s22 := ⟨_,rfl⟩
  have L22 : s22.regs.get .rsi = addr (a.slot) := by rw [arg4]
  have A22 : accessOf i22 s22 = [⟨false,addr (a.slot),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i22,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L22
  have p22 := atom ha h22 (op:=i22) rfl (by change 25 ≤ 265;decide) E22 rfl rfl rfl (.read (a.slot)) A22
  obtain ⟨T22,U22,k22⟩ := i22Write h22.atPc E22
  obtain ⟨h25,m22⟩ := h22.same T22
  have v22 : s25.regs.get .rsi = addr (a.target) := by rw [U22,L22,h22.read ha he (he.slotWord) (he.targetEq)] <;> rfl
  obtain ⟨s29,E25⟩ : ∃ t, t = step i25 s25 := ⟨_,rfl⟩
  have L25 : s25.regs.get .rdi + 48 = addr (a.state+48) := by rw [((k22 .rdi (by decide)).trans arg0)] <;> exact addrPlus _ 48
  have A25 : accessOf i25 s25 = [⟨false,addr (a.state+48),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i25,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L25
  have p25 := atom ha h25 (op:=i25) rfl (by change 29 ≤ 265;decide) E25 rfl rfl rfl (.read (a.state+48)) A25
  obtain ⟨T25,U25,k25⟩ := i25Write h25.atPc E25
  obtain ⟨h29,m25⟩ := h25.same T25
  have v25 : s29.regs.get .rdx = addr (a.now) := by rw [U25,L25,h25.read ha he (he.nowWord) (he.nowEq)] <;> rfl
  obtain ⟨s32,E29⟩ : ∃ t, t = step i29 s29 := ⟨_,rfl⟩
  have L29 : s29.regs.get .r10 = addr (a.table) := by rw [((k25 .r10 (by decide)).trans ((k22 .r10 (by decide)).trans arg2))]
  have A29 : accessOf i29 s29 = [⟨false,addr (a.table),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i29,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L29
  have p29 := atom ha h29 (op:=i29) rfl (by change 32 ≤ 265;decide) E29 rfl rfl rfl (.read (a.table)) A29
  obtain ⟨T29,U29,k29⟩ := i29Write h29.atPc E29
  obtain ⟨h32,m29⟩ := h29.same T29
  have v29 : s32.regs.get .rcx = addr (epochShift a.preset) := by rw [U29,L29,h29.read ha he (show Grant a false a.table from he.shiftWord 0 (by decide)) (he.epochEq)] <;> rfl
  obtain ⟨s35,E32⟩ : ∃ t, t = step i32 s32 := ⟨_,rfl⟩
  have p32 := atom ha h32 (op:=i32) rfl (by change 35 ≤ 265;decide) E32 rfl rfl rfl .none rfl
  obtain ⟨T32,U32,k32⟩ := i32Write h32.atPc E32
  obtain ⟨h35,m32⟩ := h32.same T32
  have v32 : s35.regs.get .r11 = addr (a.target) := by rw [U32,((k29 .rsi (by decide)).trans ((k25 .rsi (by decide)).trans v22))] <;> rfl
  obtain ⟨s38,E35⟩ : ∃ t, t = step i35 s35 := ⟨_,rfl⟩
  have p35 := atom ha h35 (op:=i35) rfl (by change 38 ≤ 265;decide) E35 rfl rfl rfl .none rfl
  obtain ⟨T35,U35,k35⟩ := i35Write h35.atPc E35
  obtain ⟨h38,m35⟩ := h35.same T35
  have v35 : s38.regs.get .rax = addr (a.now) := by rw [U35,((k32 .rdx (by decide)).trans ((k29 .rdx (by decide)).trans v25))] <;> rfl
  have shift38 : Flags.shiftCount .q ((s38.getReg .b .rcx).setWidth 8) = epochShift a.preset := by
    unfold Cpu.getReg;rw [((k35 .rcx (by decide)).trans ((k32 .rcx (by decide)).trans v29))];cases a.preset <;> rfl
  obtain ⟨s41,E38⟩ : ∃ t, t = step i38 s38 := ⟨_,rfl⟩
  have p38 := atom ha h38 (op:=i38) rfl (by change 41 ≤ 265;decide) E38 rfl rfl rfl .none rfl
  obtain ⟨T38,U38,k38⟩ := i38Write h38.atPc E38
  obtain ⟨h41,m38⟩ := h38.same T38
  have v38 : s41.regs.get .r11 = addr (a.target/2^(epochShift a.preset)) := by rw [U38,shift38,((k35 .r11 (by decide)).trans v32),rightShift _ _ he.targetLt] <;> rfl
  have shift41 : Flags.shiftCount .q ((s41.getReg .b .rcx).setWidth 8) = epochShift a.preset := by
    unfold Cpu.getReg;rw [((k38 .rcx (by decide)).trans ((k35 .rcx (by decide)).trans ((k32 .rcx (by decide)).trans v29)))];cases a.preset <;> rfl
  obtain ⟨s44,E41⟩ : ∃ t, t = step i41 s41 := ⟨_,rfl⟩
  have p41 := atom ha h41 (op:=i41) rfl (by change 44 ≤ 265;decide) E41 rfl rfl rfl .none rfl
  obtain ⟨T41,U41,k41⟩ := i41Write h41.atPc E41
  obtain ⟨h44,m41⟩ := h41.same T41
  have v41 : s44.regs.get .rax = addr (a.now/2^(epochShift a.preset)) := by rw [U41,shift41,((k38 .rax (by decide)).trans v35),rightShift _ _ he.nowLt] <;> rfl
  have hx : a.target/2^(epochShift a.preset) < cap := Nat.lt_of_le_of_lt (Nat.div_le_self ..) he.targetLt
  have hy : a.now/2^(epochShift a.preset) < cap := Nat.lt_of_le_of_lt (Nat.div_le_self ..) he.nowLt
  obtain ⟨s47,E44⟩ : ∃ t, t = step i44 s44 := ⟨_,rfl⟩
  have p44 := atom ha h44 (op:=i44) rfl (by change 47 ≤ 265;decide) E44 rfl rfl rfl .none rfl
  obtain ⟨T44,U44,F44,k44⟩ := i44Write h44.atPc E44
  obtain ⟨h47,m44⟩ := h44.same T44
  have v44 : s47.regs.get .r11 = addr (a.target/2^(epochShift a.preset)) - addr (a.now/2^(epochShift a.preset)) := by rw [U44,((k41 .r11 (by decide)).trans v38),v41] <;> rfl
  by_cases late : past a (epochShift a.preset)
  · simp only [Lantern.Reference.SlotsRoom.epochs,correction,ite_eq_left late]
    have eq : a.epochs = 0 := (epochSteps he).trans (Nat.sub_eq_zero_of_le (Nat.le_of_lt late))
    obtain ⟨s49,E47⟩ : ∃ t, t = step i47 s47 := ⟨_,rfl⟩
    have p47 := atom ha h47 (op:=i47) rfl (by change 49 ≤ 265;decide) E47 rfl rfl rfl .none rfl
    have flag47 : Cc.eval .ae s47.flags = false := by
      unfold past at late
      change (!Cc.eval .b s47.flags) = _
      rw [F44,((k41 .r11 (by decide)).trans v38),v41,below _ _ hx hy,decide_eq_true late];rfl
    obtain ⟨T47,k47,_⟩ := jump47 ha h47.atPc h47.guard E47 false flag47
    obtain ⟨h49,m47⟩ := h47.same T47
    obtain ⟨s52,E49⟩ : ∃ t, t = step i49 s49 := ⟨_,rfl⟩
    have p49 := atom ha h49 (op:=i49) rfl (by change 52 ≤ 265;decide) E49 rfl rfl rfl .none rfl
    obtain ⟨T49,U49,k49⟩ := i49Write h49.atPc E49
    obtain ⟨h52,m49⟩ := h49.same T49
    have v49 : s52.regs.get .r11 = addr (0) := by rw [U49] <;> rfl
    exact ⟨s52,⟨h52,
        ((k49 .rdi (by decide)).trans ((congrArg (fun b => b.get .rdi) k47).trans ((k44 .rdi (by decide)).trans ((k41 .rdi (by decide)).trans ((k38 .rdi (by decide)).trans ((k35 .rdi (by decide)).trans ((k32 .rdi (by decide)).trans ((k29 .rdi (by decide)).trans ((k25 .rdi (by decide)).trans ((k22 .rdi (by decide)).trans arg0)))))))))),
        ((k49 .r8 (by decide)).trans ((congrArg (fun b => b.get .r8) k47).trans ((k44 .r8 (by decide)).trans ((k41 .r8 (by decide)).trans ((k38 .r8 (by decide)).trans ((k35 .r8 (by decide)).trans ((k32 .r8 (by decide)).trans ((k29 .r8 (by decide)).trans ((k25 .r8 (by decide)).trans ((k22 .r8 (by decide)).trans arg1)))))))))),
        ((k49 .r10 (by decide)).trans ((congrArg (fun b => b.get .r10) k47).trans ((k44 .r10 (by decide)).trans ((k41 .r10 (by decide)).trans ((k38 .r10 (by decide)).trans ((k35 .r10 (by decide)).trans ((k32 .r10 (by decide)).trans ((k29 .r10 (by decide)).trans ((k25 .r10 (by decide)).trans ((k22 .r10 (by decide)).trans arg2)))))))))),
        ((k49 .r9 (by decide)).trans ((congrArg (fun b => b.get .r9) k47).trans ((k44 .r9 (by decide)).trans ((k41 .r9 (by decide)).trans ((k38 .r9 (by decide)).trans ((k35 .r9 (by decide)).trans ((k32 .r9 (by decide)).trans ((k29 .r9 (by decide)).trans ((k25 .r9 (by decide)).trans ((k22 .r9 (by decide)).trans arg3)))))))))),
        ((v49).trans (congrArg addr eq.symm)),
        ((k49 .rsi (by decide)).trans ((congrArg (fun b => b.get .rsi) k47).trans ((k44 .rsi (by decide)).trans ((k41 .rsi (by decide)).trans ((k38 .rsi (by decide)).trans ((k35 .rsi (by decide)).trans ((k32 .rsi (by decide)).trans ((k29 .rsi (by decide)).trans ((k25 .rsi (by decide)).trans v22))))))))),
        ((k49 .rdx (by decide)).trans ((congrArg (fun b => b.get .rdx) k47).trans ((k44 .rdx (by decide)).trans ((k41 .rdx (by decide)).trans ((k38 .rdx (by decide)).trans ((k35 .rdx (by decide)).trans ((k32 .rdx (by decide)).trans ((k29 .rdx (by decide)).trans v25)))))))),
        ((k49 .rbx (by decide)).trans ((congrArg (fun b => b.get .rbx) k47).trans ((k44 .rbx (by decide)).trans ((k41 .rbx (by decide)).trans ((k38 .rbx (by decide)).trans ((k35 .rbx (by decide)).trans ((k32 .rbx (by decide)).trans ((k29 .rbx (by decide)).trans ((k25 .rbx (by decide)).trans ((k22 .rbx (by decide)).trans arg5)))))))))),
        ((k49 .rbp (by decide)).trans ((congrArg (fun b => b.get .rbp) k47).trans ((k44 .rbp (by decide)).trans ((k41 .rbp (by decide)).trans ((k38 .rbp (by decide)).trans ((k35 .rbp (by decide)).trans ((k32 .rbp (by decide)).trans ((k29 .rbp (by decide)).trans ((k25 .rbp (by decide)).trans ((k22 .rbp (by decide)).trans arg6)))))))))),
        ((k49 .r12 (by decide)).trans ((congrArg (fun b => b.get .r12) k47).trans ((k44 .r12 (by decide)).trans ((k41 .r12 (by decide)).trans ((k38 .r12 (by decide)).trans ((k35 .r12 (by decide)).trans ((k32 .r12 (by decide)).trans ((k29 .r12 (by decide)).trans ((k25 .r12 (by decide)).trans ((k22 .r12 (by decide)).trans arg7)))))))))),
        ((k49 .r13 (by decide)).trans ((congrArg (fun b => b.get .r13) k47).trans ((k44 .r13 (by decide)).trans ((k41 .r13 (by decide)).trans ((k38 .r13 (by decide)).trans ((k35 .r13 (by decide)).trans ((k32 .r13 (by decide)).trans ((k29 .r13 (by decide)).trans ((k25 .r13 (by decide)).trans ((k22 .r13 (by decide)).trans arg8)))))))))),
        ((k49 .r14 (by decide)).trans ((congrArg (fun b => b.get .r14) k47).trans ((k44 .r14 (by decide)).trans ((k41 .r14 (by decide)).trans ((k38 .r14 (by decide)).trans ((k35 .r14 (by decide)).trans ((k32 .r14 (by decide)).trans ((k29 .r14 (by decide)).trans ((k25 .r14 (by decide)).trans ((k22 .r14 (by decide)).trans arg9)))))))))),
        ((k49 .r15 (by decide)).trans ((congrArg (fun b => b.get .r15) k47).trans ((k44 .r15 (by decide)).trans ((k41 .r15 (by decide)).trans ((k38 .r15 (by decide)).trans ((k35 .r15 (by decide)).trans ((k32 .r15 (by decide)).trans ((k29 .r15 (by decide)).trans ((k25 .r15 (by decide)).trans ((k22 .r15 (by decide)).trans arg10)))))))))),
        ((congrArg Mem.read m49).trans ((congrArg Mem.read m47).trans ((congrArg Mem.read m44).trans ((congrArg Mem.read m41).trans ((congrArg Mem.read m38).trans ((congrArg Mem.read m35).trans ((congrArg Mem.read m32).trans ((congrArg Mem.read m29).trans ((congrArg Mem.read m25).trans ((congrArg Mem.read m22).trans mem))))))))))⟩,
      (p22.join (p25.join (p29.join (p32.join (p35.join (p38.join (p41.join (p44.join (p47.join p49)))))))))⟩
  · simp only [Lantern.Reference.SlotsRoom.epochs,correction,ite_eq_right late]
    have le : a.now/2^(epochShift a.preset) ≤ a.target/2^(epochShift a.preset) := Nat.le_of_not_lt late
    obtain ⟨s52,E47⟩ : ∃ t, t = step i47 s47 := ⟨_,rfl⟩
    have p47 := atom ha h47 (op:=i47) rfl (by change 49 ≤ 265;decide) E47 rfl rfl rfl .none rfl
    have flag47 : Cc.eval .ae s47.flags = true := by
      unfold past at late
      change (!Cc.eval .b s47.flags) = _
      rw [F44,((k41 .r11 (by decide)).trans v38),v41,below _ _ hx hy,decide_eq_false late];rfl
    obtain ⟨T47,k47,_⟩ := jump47 ha h47.atPc h47.guard E47 true flag47
    obtain ⟨h52,m47⟩ := h47.same T47
    rw [addrMinus le,← epochSteps he] at v44
    exact ⟨s52,⟨h52,
        ((congrArg (fun b => b.get .rdi) k47).trans ((k44 .rdi (by decide)).trans ((k41 .rdi (by decide)).trans ((k38 .rdi (by decide)).trans ((k35 .rdi (by decide)).trans ((k32 .rdi (by decide)).trans ((k29 .rdi (by decide)).trans ((k25 .rdi (by decide)).trans ((k22 .rdi (by decide)).trans arg0))))))))),
        ((congrArg (fun b => b.get .r8) k47).trans ((k44 .r8 (by decide)).trans ((k41 .r8 (by decide)).trans ((k38 .r8 (by decide)).trans ((k35 .r8 (by decide)).trans ((k32 .r8 (by decide)).trans ((k29 .r8 (by decide)).trans ((k25 .r8 (by decide)).trans ((k22 .r8 (by decide)).trans arg1))))))))),
        ((congrArg (fun b => b.get .r10) k47).trans ((k44 .r10 (by decide)).trans ((k41 .r10 (by decide)).trans ((k38 .r10 (by decide)).trans ((k35 .r10 (by decide)).trans ((k32 .r10 (by decide)).trans ((k29 .r10 (by decide)).trans ((k25 .r10 (by decide)).trans ((k22 .r10 (by decide)).trans arg2))))))))),
        ((congrArg (fun b => b.get .r9) k47).trans ((k44 .r9 (by decide)).trans ((k41 .r9 (by decide)).trans ((k38 .r9 (by decide)).trans ((k35 .r9 (by decide)).trans ((k32 .r9 (by decide)).trans ((k29 .r9 (by decide)).trans ((k25 .r9 (by decide)).trans ((k22 .r9 (by decide)).trans arg3))))))))),
        ((congrArg (fun b => b.get .r11) k47).trans v44),
        ((congrArg (fun b => b.get .rsi) k47).trans ((k44 .rsi (by decide)).trans ((k41 .rsi (by decide)).trans ((k38 .rsi (by decide)).trans ((k35 .rsi (by decide)).trans ((k32 .rsi (by decide)).trans ((k29 .rsi (by decide)).trans ((k25 .rsi (by decide)).trans v22)))))))),
        ((congrArg (fun b => b.get .rdx) k47).trans ((k44 .rdx (by decide)).trans ((k41 .rdx (by decide)).trans ((k38 .rdx (by decide)).trans ((k35 .rdx (by decide)).trans ((k32 .rdx (by decide)).trans ((k29 .rdx (by decide)).trans v25))))))),
        ((congrArg (fun b => b.get .rbx) k47).trans ((k44 .rbx (by decide)).trans ((k41 .rbx (by decide)).trans ((k38 .rbx (by decide)).trans ((k35 .rbx (by decide)).trans ((k32 .rbx (by decide)).trans ((k29 .rbx (by decide)).trans ((k25 .rbx (by decide)).trans ((k22 .rbx (by decide)).trans arg5))))))))),
        ((congrArg (fun b => b.get .rbp) k47).trans ((k44 .rbp (by decide)).trans ((k41 .rbp (by decide)).trans ((k38 .rbp (by decide)).trans ((k35 .rbp (by decide)).trans ((k32 .rbp (by decide)).trans ((k29 .rbp (by decide)).trans ((k25 .rbp (by decide)).trans ((k22 .rbp (by decide)).trans arg6))))))))),
        ((congrArg (fun b => b.get .r12) k47).trans ((k44 .r12 (by decide)).trans ((k41 .r12 (by decide)).trans ((k38 .r12 (by decide)).trans ((k35 .r12 (by decide)).trans ((k32 .r12 (by decide)).trans ((k29 .r12 (by decide)).trans ((k25 .r12 (by decide)).trans ((k22 .r12 (by decide)).trans arg7))))))))),
        ((congrArg (fun b => b.get .r13) k47).trans ((k44 .r13 (by decide)).trans ((k41 .r13 (by decide)).trans ((k38 .r13 (by decide)).trans ((k35 .r13 (by decide)).trans ((k32 .r13 (by decide)).trans ((k29 .r13 (by decide)).trans ((k25 .r13 (by decide)).trans ((k22 .r13 (by decide)).trans arg8))))))))),
        ((congrArg (fun b => b.get .r14) k47).trans ((k44 .r14 (by decide)).trans ((k41 .r14 (by decide)).trans ((k38 .r14 (by decide)).trans ((k35 .r14 (by decide)).trans ((k32 .r14 (by decide)).trans ((k29 .r14 (by decide)).trans ((k25 .r14 (by decide)).trans ((k22 .r14 (by decide)).trans arg9))))))))),
        ((congrArg (fun b => b.get .r15) k47).trans ((k44 .r15 (by decide)).trans ((k41 .r15 (by decide)).trans ((k38 .r15 (by decide)).trans ((k35 .r15 (by decide)).trans ((k32 .r15 (by decide)).trans ((k29 .r15 (by decide)).trans ((k25 .r15 (by decide)).trans ((k22 .r15 (by decide)).trans arg10))))))))),
        ((congrArg Mem.read m47).trans ((congrArg Mem.read m44).trans ((congrArg Mem.read m41).trans ((congrArg Mem.read m38).trans ((congrArg Mem.read m35).trans ((congrArg Mem.read m32).trans ((congrArg Mem.read m29).trans ((congrArg Mem.read m25).trans ((congrArg Mem.read m22).trans mem)))))))))⟩,
      (p22.join (p25.join (p29.join (p32.join (p35.join (p38.join (p41.join (p44.join p47))))))))⟩

end Lantern.X86_64.SlotsRoom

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

theorem blockVote (ha : admitted e m a) (he : Entry m a) :
    ∀ {s}, (backend e m a).vote s →
    ∃ t, (if a.room 0 72 1 then (backend e m a).legacy t else (backend e m a).failed t) ∧ (backend e m a).segment s t (ticksVote a .x86_64) := by
  intro s7  hs
  obtain ⟨h7,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,mem⟩ := hs
  have vp := he.vote
  have capacity : a.room 0 72 1 ↔ (a.count 0+1)*9 ≤ a.space 0 / 8 := (wordCapacity a 0 9 1).symm
  simp only [capacity]
  obtain ⟨s13,E7⟩ : ∃ t, t = step i7 s7 := ⟨_,rfl⟩
  have p7 := atom ha h7 (op:=i7) rfl (by change 13 ≤ 868;decide) E7 rfl rfl rfl .none rfl
  obtain ⟨T7,U7,k7⟩ := i7Write h7.atPc E7
  obtain ⟨h13,m7⟩ := h7.same T7
  have v7 : s13.regs.get .r11 = addr (1) := by rw [U7] <;> rfl
  obtain ⟨s16,E13⟩ : ∃ t, t = step i13 s13 := ⟨_,rfl⟩
  have L13 : s13.regs.get .r10 = addr (a.table+0) := by rw [Nat.add_zero,((k7 .r10 (by decide)).trans arg2)]
  have A13 : accessOf i13 s13 = [⟨false,addr (a.table+0),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i13,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L13
  have p13 := atom ha h13 (op:=i13) rfl (by change 16 ≤ 868;decide) E13 rfl rfl rfl (.read (a.table+0)) A13
  obtain ⟨T13,U13,k13⟩ := i13Write h13.atPc E13
  obtain ⟨h16,m13⟩ := h13.same T13
  have v13 : s16.regs.get .rcx = addr (a.field 0) := by rw [U13,L13,h13.read ha he (he.tableWord 0 (by decide) (by decide)) (he.layout 0 (by decide) (by decide))] <;> rfl
  obtain ⟨s19,E16⟩ : ∃ t, t = step i16 s16 := ⟨_,rfl⟩
  have p16 := atom ha h16 (op:=i16) rfl (by change 19 ≤ 868;decide) E16 rfl rfl rfl .none rfl
  obtain ⟨T16,U16,k16⟩ := i16Write h16.atPc E16
  obtain ⟨h19,m16⟩ := h16.same T16
  have v16 : s19.regs.get .rcx = addr (a.slot 0) := by rw [U16,v13,((k13 .rdi (by decide)).trans ((k7 .rdi (by decide)).trans arg0)),BitVec.add_comm,addrPlus] <;> rfl
  obtain ⟨s23,E19⟩ : ∃ t, t = step i19 s19 := ⟨_,rfl⟩
  have L19 : s19.regs.get .r10 + 8 = addr (a.table+8) := by rw [((k16 .r10 (by decide)).trans ((k13 .r10 (by decide)).trans ((k7 .r10 (by decide)).trans arg2)))] <;> exact addrPlus _ 8
  have A19 : accessOf i19 s19 = [⟨false,addr (a.table+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i19,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L19
  have p19 := atom ha h19 (op:=i19) rfl (by change 23 ≤ 868;decide) E19 rfl rfl rfl (.read (a.table+8)) A19
  obtain ⟨T19,U19,k19⟩ := i19Write h19.atPc E19
  obtain ⟨h23,m19⟩ := h19.same T19
  have v19 : s23.regs.get .rdx = addr (a.field 8) := by rw [U19,L19,h19.read ha he (he.tableWord 8 (by decide) (by decide)) (he.layout 8 (by decide) (by decide))] <;> rfl
  obtain ⟨s26,E23⟩ : ∃ t, t = step i23 s23 := ⟨_,rfl⟩
  have p23 := atom ha h23 (op:=i23) rfl (by change 26 ≤ 868;decide) E23 rfl rfl rfl .none rfl
  obtain ⟨T23,U23,k23⟩ := i23Write h23.atPc E23
  obtain ⟨h26,m23⟩ := h23.same T23
  have v23 : s26.regs.get .rdx = addr (a.slot 8) := by rw [U23,v19,((k19 .rdi (by decide)).trans ((k16 .rdi (by decide)).trans ((k13 .rdi (by decide)).trans ((k7 .rdi (by decide)).trans arg0)))),BitVec.add_comm,addrPlus] <;> rfl
  obtain ⟨s29,E26⟩ : ∃ t, t = step i26 s26 := ⟨_,rfl⟩
  have L26 : s26.regs.get .rdx = addr (a.slot 8) := by rw [v23]
  have A26 : accessOf i26 s26 = [⟨false,addr (a.slot 8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i26,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L26
  have p26 := atom ha h26 (op:=i26) rfl (by change 29 ≤ 868;decide) E26 rfl rfl rfl (.read (a.slot 8)) A26
  obtain ⟨T26,U26,k26⟩ := i26Write h26.atPc E26
  obtain ⟨h29,m26⟩ := h26.same T26
  have v26 : s29.regs.get .rdx = addr (a.first 8) := by rw [U26,L26,h26.read ha he (vp.stop.word he) (vp.stop.value)] <;> rfl
  obtain ⟨s32,E29⟩ : ∃ t, t = step i29 s29 := ⟨_,rfl⟩
  have L29 : s29.regs.get .rcx = addr (a.slot 0) := by rw [((k26 .rcx (by decide)).trans ((k23 .rcx (by decide)).trans ((k19 .rcx (by decide)).trans v16)))]
  have A29 : accessOf i29 s29 = [⟨false,addr (a.slot 0),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i29,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L29
  have p29 := atom ha h29 (op:=i29) rfl (by change 32 ≤ 868;decide) E29 rfl rfl rfl (.read (a.slot 0)) A29
  obtain ⟨T29,U29,k29⟩ := i29Write h29.atPc E29
  obtain ⟨h32,m29⟩ := h29.same T29
  have v29 : s32.regs.get .rax = addr (a.first 0) := by rw [U29,L29,h29.read ha he (vp.start.word he) (vp.start.value)] <;> rfl
  obtain ⟨s35,E32⟩ : ∃ t, t = step i32 s32 := ⟨_,rfl⟩
  have p32 := atom ha h32 (op:=i32) rfl (by change 35 ≤ 868;decide) E32 rfl rfl rfl .none rfl
  obtain ⟨T32,U32,k32⟩ := i32Write h32.atPc E32
  obtain ⟨h35,m32⟩ := h32.same T32
  have v32 : s35.regs.get .rdx = addr (a.space 0) := by rw [U32,((k29 .rdx (by decide)).trans v26),v29,addrMinus (vp.ordered)] <;> rfl
  obtain ⟨s39,E35⟩ : ∃ t, t = step i35 s35 := ⟨_,rfl⟩
  have L35 : s35.regs.get .rcx + 8 = addr (a.slot 0+8) := by rw [((k32 .rcx (by decide)).trans ((k29 .rcx (by decide)).trans ((k26 .rcx (by decide)).trans ((k23 .rcx (by decide)).trans ((k19 .rcx (by decide)).trans v16)))))] <;> exact addrPlus _ 8
  have A35 : accessOf i35 s35 = [⟨false,addr (a.slot 0+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i35,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L35
  have p35 := atom ha h35 (op:=i35) rfl (by change 39 ≤ 868;decide) E35 rfl rfl rfl (.read (a.slot 0+8)) A35
  obtain ⟨T35,U35,k35⟩ := i35Write h35.atPc E35
  obtain ⟨h39,m35⟩ := h35.same T35
  have v35 : s39.regs.get .rax = addr (a.count 0) := by rw [U35,L35,h35.read ha he (vp.word he) (vp.count)] <;> rfl
  obtain ⟨s42,E39⟩ : ∃ t, t = step i39 s39 := ⟨_,rfl⟩
  have p39 := atom ha h39 (op:=i39) rfl (by change 42 ≤ 868;decide) E39 rfl rfl rfl .none rfl
  obtain ⟨T39,U39,k39⟩ := i39Write h39.atPc E39
  obtain ⟨h42,m39⟩ := h39.same T39
  have v39 : s42.regs.get .rax = addr (a.count 0+1) := by rw [U39,v35,((k35 .r11 (by decide)).trans ((k32 .r11 (by decide)).trans ((k29 .r11 (by decide)).trans ((k26 .r11 (by decide)).trans ((k23 .r11 (by decide)).trans ((k19 .r11 (by decide)).trans ((k16 .r11 (by decide)).trans ((k13 .r11 (by decide)).trans v7)))))))),addrPlus] <;> rfl
  obtain ⟨s46,E42⟩ : ∃ t, t = step i42 s42 := ⟨_,rfl⟩
  have p42 := atom ha h42 (op:=i42) rfl (by change 46 ≤ 868;decide) E42 rfl rfl rfl .none rfl
  obtain ⟨T42,U42,k42⟩ := i42Write h42.atPc E42
  obtain ⟨h46,m42⟩ := h42.same T42
  have v42 : s46.regs.get .rdx = addr (a.space 0 / 8) := by rw [U42,((k39 .rdx (by decide)).trans ((k35 .rdx (by decide)).trans v32)),rightShift _ 3 (vp.spaceLt he)] <;> rfl
  obtain ⟨s51,E46⟩ : ∃ t, t = step i46 s46 := ⟨_,rfl⟩
  have p46 := atom ha h46 (op:=i46) rfl (by change 51 ≤ 868;decide) E46 rfl rfl rfl .none rfl
  obtain ⟨T46,U46,k46⟩ := i46Write h46.atPc E46
  obtain ⟨h51,m46⟩ := h46.same T46
  have v46 : s51.regs.get .rcx = addr (9) := by rw [U46] <;> rfl
  obtain ⟨s55,E51⟩ : ∃ t, t = step i51 s51 := ⟨_,rfl⟩
  have p51 := atom ha h51 (op:=i51) rfl (by change 55 ≤ 868;decide) E51 rfl rfl rfl .none rfl
  obtain ⟨T51,U51,k51⟩ := i51Write h51.atPc E51
  obtain ⟨h55,m51⟩ := h51.same T51
  have v51 : s55.regs.get .rax = addr ((a.count 0+1)*9) := by rw [U51,((k46 .rax (by decide)).trans ((k42 .rax (by decide)).trans v39)),v46,addrMul] <;> rfl
  obtain ⟨s58,E55⟩ : ∃ t, t = step i55 s55 := ⟨_,rfl⟩
  have p55 := atom ha h55 (op:=i55) rfl (by change 58 ≤ 868;decide) E55 rfl rfl rfl .none rfl
  obtain ⟨T55,F55,k55⟩ := i55Write h55.atPc E55
  obtain ⟨h58,m55⟩ := h55.same T55
  by_cases ok : (a.count 0+1)*9 ≤ a.space 0 / 8
  · simp only [ite_eq_left ok]
    obtain ⟨s64,E58⟩ : ∃ t, t = step i58 s58 := ⟨_,rfl⟩
    have p58 := atom ha h58 (op:=i58) rfl (by change 64 ≤ 868;decide) E58 rfl rfl rfl .none rfl
    have flag58 : Cc.eval .b s58.flags = false := by
      rw [F55,((k51 .rdx (by decide)).trans ((k46 .rdx (by decide)).trans v42)),v51,below _ _ (vp.wordsLt he) (need0 he vp)];exact decide_eq_false (Nat.not_lt.mpr ok)
    obtain ⟨T58,k58,_⟩ := jump58 ha h58.atPc h58.guard E58 false flag58
    obtain ⟨h64,m58⟩ := h58.same T58
    exact ⟨s64,⟨h64,
        ((congrArg (fun b => b.get .rdi) k58).trans ((congrArg (fun b => b.get .rdi) k55).trans ((k51 .rdi (by decide)).trans ((k46 .rdi (by decide)).trans ((k42 .rdi (by decide)).trans ((k39 .rdi (by decide)).trans ((k35 .rdi (by decide)).trans ((k32 .rdi (by decide)).trans ((k29 .rdi (by decide)).trans ((k26 .rdi (by decide)).trans ((k23 .rdi (by decide)).trans ((k19 .rdi (by decide)).trans ((k16 .rdi (by decide)).trans ((k13 .rdi (by decide)).trans ((k7 .rdi (by decide)).trans arg0))))))))))))))),
        ((congrArg (fun b => b.get .rsi) k58).trans ((congrArg (fun b => b.get .rsi) k55).trans ((k51 .rsi (by decide)).trans ((k46 .rsi (by decide)).trans ((k42 .rsi (by decide)).trans ((k39 .rsi (by decide)).trans ((k35 .rsi (by decide)).trans ((k32 .rsi (by decide)).trans ((k29 .rsi (by decide)).trans ((k26 .rsi (by decide)).trans ((k23 .rsi (by decide)).trans ((k19 .rsi (by decide)).trans ((k16 .rsi (by decide)).trans ((k13 .rsi (by decide)).trans ((k7 .rsi (by decide)).trans arg1))))))))))))))),
        ((congrArg (fun b => b.get .r10) k58).trans ((congrArg (fun b => b.get .r10) k55).trans ((k51 .r10 (by decide)).trans ((k46 .r10 (by decide)).trans ((k42 .r10 (by decide)).trans ((k39 .r10 (by decide)).trans ((k35 .r10 (by decide)).trans ((k32 .r10 (by decide)).trans ((k29 .r10 (by decide)).trans ((k26 .r10 (by decide)).trans ((k23 .r10 (by decide)).trans ((k19 .r10 (by decide)).trans ((k16 .r10 (by decide)).trans ((k13 .r10 (by decide)).trans ((k7 .r10 (by decide)).trans arg2))))))))))))))),
        ((congrArg (fun b => b.get .rbx) k58).trans ((congrArg (fun b => b.get .rbx) k55).trans ((k51 .rbx (by decide)).trans ((k46 .rbx (by decide)).trans ((k42 .rbx (by decide)).trans ((k39 .rbx (by decide)).trans ((k35 .rbx (by decide)).trans ((k32 .rbx (by decide)).trans ((k29 .rbx (by decide)).trans ((k26 .rbx (by decide)).trans ((k23 .rbx (by decide)).trans ((k19 .rbx (by decide)).trans ((k16 .rbx (by decide)).trans ((k13 .rbx (by decide)).trans ((k7 .rbx (by decide)).trans arg3))))))))))))))),
        ((congrArg (fun b => b.get .rbp) k58).trans ((congrArg (fun b => b.get .rbp) k55).trans ((k51 .rbp (by decide)).trans ((k46 .rbp (by decide)).trans ((k42 .rbp (by decide)).trans ((k39 .rbp (by decide)).trans ((k35 .rbp (by decide)).trans ((k32 .rbp (by decide)).trans ((k29 .rbp (by decide)).trans ((k26 .rbp (by decide)).trans ((k23 .rbp (by decide)).trans ((k19 .rbp (by decide)).trans ((k16 .rbp (by decide)).trans ((k13 .rbp (by decide)).trans ((k7 .rbp (by decide)).trans arg4))))))))))))))),
        ((congrArg (fun b => b.get .r12) k58).trans ((congrArg (fun b => b.get .r12) k55).trans ((k51 .r12 (by decide)).trans ((k46 .r12 (by decide)).trans ((k42 .r12 (by decide)).trans ((k39 .r12 (by decide)).trans ((k35 .r12 (by decide)).trans ((k32 .r12 (by decide)).trans ((k29 .r12 (by decide)).trans ((k26 .r12 (by decide)).trans ((k23 .r12 (by decide)).trans ((k19 .r12 (by decide)).trans ((k16 .r12 (by decide)).trans ((k13 .r12 (by decide)).trans ((k7 .r12 (by decide)).trans arg5))))))))))))))),
        ((congrArg (fun b => b.get .r13) k58).trans ((congrArg (fun b => b.get .r13) k55).trans ((k51 .r13 (by decide)).trans ((k46 .r13 (by decide)).trans ((k42 .r13 (by decide)).trans ((k39 .r13 (by decide)).trans ((k35 .r13 (by decide)).trans ((k32 .r13 (by decide)).trans ((k29 .r13 (by decide)).trans ((k26 .r13 (by decide)).trans ((k23 .r13 (by decide)).trans ((k19 .r13 (by decide)).trans ((k16 .r13 (by decide)).trans ((k13 .r13 (by decide)).trans ((k7 .r13 (by decide)).trans arg6))))))))))))))),
        ((congrArg (fun b => b.get .r14) k58).trans ((congrArg (fun b => b.get .r14) k55).trans ((k51 .r14 (by decide)).trans ((k46 .r14 (by decide)).trans ((k42 .r14 (by decide)).trans ((k39 .r14 (by decide)).trans ((k35 .r14 (by decide)).trans ((k32 .r14 (by decide)).trans ((k29 .r14 (by decide)).trans ((k26 .r14 (by decide)).trans ((k23 .r14 (by decide)).trans ((k19 .r14 (by decide)).trans ((k16 .r14 (by decide)).trans ((k13 .r14 (by decide)).trans ((k7 .r14 (by decide)).trans arg7))))))))))))))),
        ((congrArg (fun b => b.get .r15) k58).trans ((congrArg (fun b => b.get .r15) k55).trans ((k51 .r15 (by decide)).trans ((k46 .r15 (by decide)).trans ((k42 .r15 (by decide)).trans ((k39 .r15 (by decide)).trans ((k35 .r15 (by decide)).trans ((k32 .r15 (by decide)).trans ((k29 .r15 (by decide)).trans ((k26 .r15 (by decide)).trans ((k23 .r15 (by decide)).trans ((k19 .r15 (by decide)).trans ((k16 .r15 (by decide)).trans ((k13 .r15 (by decide)).trans ((k7 .r15 (by decide)).trans arg8))))))))))))))),
        ((congrArg Mem.read m58).trans ((congrArg Mem.read m55).trans ((congrArg Mem.read m51).trans ((congrArg Mem.read m46).trans ((congrArg Mem.read m42).trans ((congrArg Mem.read m39).trans ((congrArg Mem.read m35).trans ((congrArg Mem.read m32).trans ((congrArg Mem.read m29).trans ((congrArg Mem.read m26).trans ((congrArg Mem.read m23).trans ((congrArg Mem.read m19).trans ((congrArg Mem.read m16).trans ((congrArg Mem.read m13).trans ((congrArg Mem.read m7).trans mem)))))))))))))))⟩,
      (p7.join (p13.join (p16.join (p19.join (p23.join (p26.join (p29.join (p32.join (p35.join (p39.join (p42.join (p46.join (p51.join (p55.join p58))))))))))))))⟩
  · simp only [ite_eq_right ok]
    obtain ⟨s862,E58⟩ : ∃ t, t = step i58 s58 := ⟨_,rfl⟩
    have p58 := atom ha h58 (op:=i58) rfl (by change 64 ≤ 868;decide) E58 rfl rfl rfl .none rfl
    have flag58 : Cc.eval .b s58.flags = true := by
      rw [F55,((k51 .rdx (by decide)).trans ((k46 .rdx (by decide)).trans v42)),v51,below _ _ (vp.wordsLt he) (need0 he vp)];exact decide_eq_true (Nat.lt_of_not_le ok)
    obtain ⟨T58,k58,_⟩ := jump58 ha h58.atPc h58.guard E58 true flag58
    obtain ⟨h862,m58⟩ := h58.same T58
    exact ⟨s862,⟨h862,
        ((congrArg (fun b => b.get .rbx) k58).trans ((congrArg (fun b => b.get .rbx) k55).trans ((k51 .rbx (by decide)).trans ((k46 .rbx (by decide)).trans ((k42 .rbx (by decide)).trans ((k39 .rbx (by decide)).trans ((k35 .rbx (by decide)).trans ((k32 .rbx (by decide)).trans ((k29 .rbx (by decide)).trans ((k26 .rbx (by decide)).trans ((k23 .rbx (by decide)).trans ((k19 .rbx (by decide)).trans ((k16 .rbx (by decide)).trans ((k13 .rbx (by decide)).trans ((k7 .rbx (by decide)).trans arg3))))))))))))))),
        ((congrArg (fun b => b.get .rbp) k58).trans ((congrArg (fun b => b.get .rbp) k55).trans ((k51 .rbp (by decide)).trans ((k46 .rbp (by decide)).trans ((k42 .rbp (by decide)).trans ((k39 .rbp (by decide)).trans ((k35 .rbp (by decide)).trans ((k32 .rbp (by decide)).trans ((k29 .rbp (by decide)).trans ((k26 .rbp (by decide)).trans ((k23 .rbp (by decide)).trans ((k19 .rbp (by decide)).trans ((k16 .rbp (by decide)).trans ((k13 .rbp (by decide)).trans ((k7 .rbp (by decide)).trans arg4))))))))))))))),
        ((congrArg (fun b => b.get .r12) k58).trans ((congrArg (fun b => b.get .r12) k55).trans ((k51 .r12 (by decide)).trans ((k46 .r12 (by decide)).trans ((k42 .r12 (by decide)).trans ((k39 .r12 (by decide)).trans ((k35 .r12 (by decide)).trans ((k32 .r12 (by decide)).trans ((k29 .r12 (by decide)).trans ((k26 .r12 (by decide)).trans ((k23 .r12 (by decide)).trans ((k19 .r12 (by decide)).trans ((k16 .r12 (by decide)).trans ((k13 .r12 (by decide)).trans ((k7 .r12 (by decide)).trans arg5))))))))))))))),
        ((congrArg (fun b => b.get .r13) k58).trans ((congrArg (fun b => b.get .r13) k55).trans ((k51 .r13 (by decide)).trans ((k46 .r13 (by decide)).trans ((k42 .r13 (by decide)).trans ((k39 .r13 (by decide)).trans ((k35 .r13 (by decide)).trans ((k32 .r13 (by decide)).trans ((k29 .r13 (by decide)).trans ((k26 .r13 (by decide)).trans ((k23 .r13 (by decide)).trans ((k19 .r13 (by decide)).trans ((k16 .r13 (by decide)).trans ((k13 .r13 (by decide)).trans ((k7 .r13 (by decide)).trans arg6))))))))))))))),
        ((congrArg (fun b => b.get .r14) k58).trans ((congrArg (fun b => b.get .r14) k55).trans ((k51 .r14 (by decide)).trans ((k46 .r14 (by decide)).trans ((k42 .r14 (by decide)).trans ((k39 .r14 (by decide)).trans ((k35 .r14 (by decide)).trans ((k32 .r14 (by decide)).trans ((k29 .r14 (by decide)).trans ((k26 .r14 (by decide)).trans ((k23 .r14 (by decide)).trans ((k19 .r14 (by decide)).trans ((k16 .r14 (by decide)).trans ((k13 .r14 (by decide)).trans ((k7 .r14 (by decide)).trans arg7))))))))))))))),
        ((congrArg (fun b => b.get .r15) k58).trans ((congrArg (fun b => b.get .r15) k55).trans ((k51 .r15 (by decide)).trans ((k46 .r15 (by decide)).trans ((k42 .r15 (by decide)).trans ((k39 .r15 (by decide)).trans ((k35 .r15 (by decide)).trans ((k32 .r15 (by decide)).trans ((k29 .r15 (by decide)).trans ((k26 .r15 (by decide)).trans ((k23 .r15 (by decide)).trans ((k19 .r15 (by decide)).trans ((k16 .r15 (by decide)).trans ((k13 .r15 (by decide)).trans ((k7 .r15 (by decide)).trans arg8))))))))))))))),
        ((congrArg Mem.read m58).trans ((congrArg Mem.read m55).trans ((congrArg Mem.read m51).trans ((congrArg Mem.read m46).trans ((congrArg Mem.read m42).trans ((congrArg Mem.read m39).trans ((congrArg Mem.read m35).trans ((congrArg Mem.read m32).trans ((congrArg Mem.read m29).trans ((congrArg Mem.read m26).trans ((congrArg Mem.read m23).trans ((congrArg Mem.read m19).trans ((congrArg Mem.read m16).trans ((congrArg Mem.read m13).trans ((congrArg Mem.read m7).trans mem)))))))))))))))⟩,
      (p7.join (p13.join (p16.join (p19.join (p23.join (p26.join (p29.join (p32.join (p35.join (p39.join (p42.join (p46.join (p51.join (p55.join p58))))))))))))))⟩

end Lantern.X86_64.BlockRoom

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

theorem blockCurrentFlags (ha : admitted e m a) (he : Entry m a) :
    ∀ {s}, a.legacy → a.fork ≠ .phase0 → (backend e m a).currentFlags s →
    ∃ t, (if a.room 32 1 a.extra then (backend e m a).inactivity t else (backend e m a).failed t) ∧ (backend e m a).segment s t (ticksCurrentFlags a .x86_64) := by
  intro s238 hl hp hs
  obtain ⟨h238,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,arg9,mem⟩ := hs
  have vr := he.registry hl
  have vp := (vr.currentFlags hp)
  have capacity : a.room 32 1 a.extra ↔ a.count 32+a.extra ≤ a.space 32 := by simp [Args.room]
  simp only [capacity]
  obtain ⟨s242,E238⟩ : ∃ t, t = step i238 s238 := ⟨_,rfl⟩
  have L238 : s238.regs.get .r10 + 32 = addr (a.table+32) := by rw [arg2] <;> exact addrPlus _ 32
  have A238 : accessOf i238 s238 = [⟨false,addr (a.table+32),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i238,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L238
  have p238 := atom ha h238 (op:=i238) rfl (by change 242 ≤ 868;decide) E238 rfl rfl rfl (.read (a.table+32)) A238
  obtain ⟨T238,U238,k238⟩ := i238Write h238.atPc E238
  obtain ⟨h242,m238⟩ := h238.same T238
  have v238 : s242.regs.get .rcx = addr (a.field 32) := by rw [U238,L238,h238.read ha he (he.tableWord 32 (by decide) (by decide)) (he.layout 32 (by decide) (by decide))] <;> rfl
  obtain ⟨s245,E242⟩ : ∃ t, t = step i242 s242 := ⟨_,rfl⟩
  have p242 := atom ha h242 (op:=i242) rfl (by change 245 ≤ 868;decide) E242 rfl rfl rfl .none rfl
  obtain ⟨T242,U242,k242⟩ := i242Write h242.atPc E242
  obtain ⟨h245,m242⟩ := h242.same T242
  have v242 : s245.regs.get .rcx = addr (a.slot 32) := by rw [U242,v238,((k238 .rdi (by decide)).trans arg0),BitVec.add_comm,addrPlus] <;> rfl
  obtain ⟨s249,E245⟩ : ∃ t, t = step i245 s245 := ⟨_,rfl⟩
  have L245 : s245.regs.get .r10 + 40 = addr (a.table+40) := by rw [((k242 .r10 (by decide)).trans ((k238 .r10 (by decide)).trans arg2))] <;> exact addrPlus _ 40
  have A245 : accessOf i245 s245 = [⟨false,addr (a.table+40),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i245,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L245
  have p245 := atom ha h245 (op:=i245) rfl (by change 249 ≤ 868;decide) E245 rfl rfl rfl (.read (a.table+40)) A245
  obtain ⟨T245,U245,k245⟩ := i245Write h245.atPc E245
  obtain ⟨h249,m245⟩ := h245.same T245
  have v245 : s249.regs.get .rdx = addr (a.field 40) := by rw [U245,L245,h245.read ha he (he.tableWord 40 (by decide) (by decide)) (he.layout 40 (by decide) (by decide))] <;> rfl
  obtain ⟨s252,E249⟩ : ∃ t, t = step i249 s249 := ⟨_,rfl⟩
  have p249 := atom ha h249 (op:=i249) rfl (by change 252 ≤ 868;decide) E249 rfl rfl rfl .none rfl
  obtain ⟨T249,U249,k249⟩ := i249Write h249.atPc E249
  obtain ⟨h252,m249⟩ := h249.same T249
  have v249 : s252.regs.get .rdx = addr (a.slot 40) := by rw [U249,v245,((k245 .rdi (by decide)).trans ((k242 .rdi (by decide)).trans ((k238 .rdi (by decide)).trans arg0))),BitVec.add_comm,addrPlus] <;> rfl
  obtain ⟨s255,E252⟩ : ∃ t, t = step i252 s252 := ⟨_,rfl⟩
  have L252 : s252.regs.get .rdx = addr (a.slot 40) := by rw [v249]
  have A252 : accessOf i252 s252 = [⟨false,addr (a.slot 40),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i252,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L252
  have p252 := atom ha h252 (op:=i252) rfl (by change 255 ≤ 868;decide) E252 rfl rfl rfl (.read (a.slot 40)) A252
  obtain ⟨T252,U252,k252⟩ := i252Write h252.atPc E252
  obtain ⟨h255,m252⟩ := h252.same T252
  have v252 : s255.regs.get .rdx = addr (a.first 40) := by rw [U252,L252,h252.read ha he (vp.stop.word he) (vp.stop.value)] <;> rfl
  obtain ⟨s258,E255⟩ : ∃ t, t = step i255 s255 := ⟨_,rfl⟩
  have L255 : s255.regs.get .rcx = addr (a.slot 32) := by rw [((k252 .rcx (by decide)).trans ((k249 .rcx (by decide)).trans ((k245 .rcx (by decide)).trans v242)))]
  have A255 : accessOf i255 s255 = [⟨false,addr (a.slot 32),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i255,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L255
  have p255 := atom ha h255 (op:=i255) rfl (by change 258 ≤ 868;decide) E255 rfl rfl rfl (.read (a.slot 32)) A255
  obtain ⟨T255,U255,k255⟩ := i255Write h255.atPc E255
  obtain ⟨h258,m255⟩ := h255.same T255
  have v255 : s258.regs.get .rax = addr (a.first 32) := by rw [U255,L255,h255.read ha he (vp.start.word he) (vp.start.value)] <;> rfl
  obtain ⟨s261,E258⟩ : ∃ t, t = step i258 s258 := ⟨_,rfl⟩
  have p258 := atom ha h258 (op:=i258) rfl (by change 261 ≤ 868;decide) E258 rfl rfl rfl .none rfl
  obtain ⟨T258,U258,k258⟩ := i258Write h258.atPc E258
  obtain ⟨h261,m258⟩ := h258.same T258
  have v258 : s261.regs.get .rdx = addr (a.space 32) := by rw [U258,((k255 .rdx (by decide)).trans v252),v255,addrMinus (vp.ordered)] <;> rfl
  obtain ⟨s265,E261⟩ : ∃ t, t = step i261 s261 := ⟨_,rfl⟩
  have L261 : s261.regs.get .rcx + 8 = addr (a.slot 32+8) := by rw [((k258 .rcx (by decide)).trans ((k255 .rcx (by decide)).trans ((k252 .rcx (by decide)).trans ((k249 .rcx (by decide)).trans ((k245 .rcx (by decide)).trans v242)))))] <;> exact addrPlus _ 8
  have A261 : accessOf i261 s261 = [⟨false,addr (a.slot 32+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i261,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L261
  have p261 := atom ha h261 (op:=i261) rfl (by change 265 ≤ 868;decide) E261 rfl rfl rfl (.read (a.slot 32+8)) A261
  obtain ⟨T261,U261,k261⟩ := i261Write h261.atPc E261
  obtain ⟨h265,m261⟩ := h261.same T261
  have v261 : s265.regs.get .rax = addr (a.count 32) := by rw [U261,L261,h261.read ha he (vp.word he) (vp.count)] <;> rfl
  obtain ⟨s268,E265⟩ : ∃ t, t = step i265 s265 := ⟨_,rfl⟩
  have p265 := atom ha h265 (op:=i265) rfl (by change 268 ≤ 868;decide) E265 rfl rfl rfl .none rfl
  obtain ⟨T265,U265,k265⟩ := i265Write h265.atPc E265
  obtain ⟨h268,m265⟩ := h265.same T265
  have v265 : s268.regs.get .rax = addr (a.count 32+a.extra) := by rw [U265,v261,((k261 .r11 (by decide)).trans ((k258 .r11 (by decide)).trans ((k255 .r11 (by decide)).trans ((k252 .r11 (by decide)).trans ((k249 .r11 (by decide)).trans ((k245 .r11 (by decide)).trans ((k242 .r11 (by decide)).trans ((k238 .r11 (by decide)).trans arg3)))))))),addrPlus] <;> rfl
  obtain ⟨s271,E268⟩ : ∃ t, t = step i268 s268 := ⟨_,rfl⟩
  have p268 := atom ha h268 (op:=i268) rfl (by change 271 ≤ 868;decide) E268 rfl rfl rfl .none rfl
  obtain ⟨T268,F268,k268⟩ := i268Write h268.atPc E268
  obtain ⟨h271,m268⟩ := h268.same T268
  by_cases ok : a.count 32+a.extra ≤ a.space 32
  · simp only [ite_eq_left ok]
    obtain ⟨s277,E271⟩ : ∃ t, t = step i271 s271 := ⟨_,rfl⟩
    have p271 := atom ha h271 (op:=i271) rfl (by change 277 ≤ 868;decide) E271 rfl rfl rfl .none rfl
    have flag271 : Cc.eval .b s271.flags = false := by
      rw [F268,((k265 .rdx (by decide)).trans ((k261 .rdx (by decide)).trans v258)),v265,below _ _ (vp.spaceLt he) (by simpa using vr.needLt (i:=32) (n:=1) (by decide) (Or.inr hp) (by decide))];exact decide_eq_false (Nat.not_lt.mpr ok)
    obtain ⟨T271,k271,_⟩ := jump271 ha h271.atPc h271.guard E271 false flag271
    obtain ⟨h277,m271⟩ := h271.same T271
    exact ⟨s277,⟨h277,
        ((congrArg (fun b => b.get .rdi) k271).trans ((congrArg (fun b => b.get .rdi) k268).trans ((k265 .rdi (by decide)).trans ((k261 .rdi (by decide)).trans ((k258 .rdi (by decide)).trans ((k255 .rdi (by decide)).trans ((k252 .rdi (by decide)).trans ((k249 .rdi (by decide)).trans ((k245 .rdi (by decide)).trans ((k242 .rdi (by decide)).trans ((k238 .rdi (by decide)).trans arg0))))))))))),
        ((congrArg (fun b => b.get .rsi) k271).trans ((congrArg (fun b => b.get .rsi) k268).trans ((k265 .rsi (by decide)).trans ((k261 .rsi (by decide)).trans ((k258 .rsi (by decide)).trans ((k255 .rsi (by decide)).trans ((k252 .rsi (by decide)).trans ((k249 .rsi (by decide)).trans ((k245 .rsi (by decide)).trans ((k242 .rsi (by decide)).trans ((k238 .rsi (by decide)).trans arg1))))))))))),
        ((congrArg (fun b => b.get .r10) k271).trans ((congrArg (fun b => b.get .r10) k268).trans ((k265 .r10 (by decide)).trans ((k261 .r10 (by decide)).trans ((k258 .r10 (by decide)).trans ((k255 .r10 (by decide)).trans ((k252 .r10 (by decide)).trans ((k249 .r10 (by decide)).trans ((k245 .r10 (by decide)).trans ((k242 .r10 (by decide)).trans ((k238 .r10 (by decide)).trans arg2))))))))))),
        ((congrArg (fun b => b.get .r11) k271).trans ((congrArg (fun b => b.get .r11) k268).trans ((k265 .r11 (by decide)).trans ((k261 .r11 (by decide)).trans ((k258 .r11 (by decide)).trans ((k255 .r11 (by decide)).trans ((k252 .r11 (by decide)).trans ((k249 .r11 (by decide)).trans ((k245 .r11 (by decide)).trans ((k242 .r11 (by decide)).trans ((k238 .r11 (by decide)).trans arg3))))))))))),
        ((congrArg (fun b => b.get .rbx) k271).trans ((congrArg (fun b => b.get .rbx) k268).trans ((k265 .rbx (by decide)).trans ((k261 .rbx (by decide)).trans ((k258 .rbx (by decide)).trans ((k255 .rbx (by decide)).trans ((k252 .rbx (by decide)).trans ((k249 .rbx (by decide)).trans ((k245 .rbx (by decide)).trans ((k242 .rbx (by decide)).trans ((k238 .rbx (by decide)).trans arg4))))))))))),
        ((congrArg (fun b => b.get .rbp) k271).trans ((congrArg (fun b => b.get .rbp) k268).trans ((k265 .rbp (by decide)).trans ((k261 .rbp (by decide)).trans ((k258 .rbp (by decide)).trans ((k255 .rbp (by decide)).trans ((k252 .rbp (by decide)).trans ((k249 .rbp (by decide)).trans ((k245 .rbp (by decide)).trans ((k242 .rbp (by decide)).trans ((k238 .rbp (by decide)).trans arg5))))))))))),
        ((congrArg (fun b => b.get .r12) k271).trans ((congrArg (fun b => b.get .r12) k268).trans ((k265 .r12 (by decide)).trans ((k261 .r12 (by decide)).trans ((k258 .r12 (by decide)).trans ((k255 .r12 (by decide)).trans ((k252 .r12 (by decide)).trans ((k249 .r12 (by decide)).trans ((k245 .r12 (by decide)).trans ((k242 .r12 (by decide)).trans ((k238 .r12 (by decide)).trans arg6))))))))))),
        ((congrArg (fun b => b.get .r13) k271).trans ((congrArg (fun b => b.get .r13) k268).trans ((k265 .r13 (by decide)).trans ((k261 .r13 (by decide)).trans ((k258 .r13 (by decide)).trans ((k255 .r13 (by decide)).trans ((k252 .r13 (by decide)).trans ((k249 .r13 (by decide)).trans ((k245 .r13 (by decide)).trans ((k242 .r13 (by decide)).trans ((k238 .r13 (by decide)).trans arg7))))))))))),
        ((congrArg (fun b => b.get .r14) k271).trans ((congrArg (fun b => b.get .r14) k268).trans ((k265 .r14 (by decide)).trans ((k261 .r14 (by decide)).trans ((k258 .r14 (by decide)).trans ((k255 .r14 (by decide)).trans ((k252 .r14 (by decide)).trans ((k249 .r14 (by decide)).trans ((k245 .r14 (by decide)).trans ((k242 .r14 (by decide)).trans ((k238 .r14 (by decide)).trans arg8))))))))))),
        ((congrArg (fun b => b.get .r15) k271).trans ((congrArg (fun b => b.get .r15) k268).trans ((k265 .r15 (by decide)).trans ((k261 .r15 (by decide)).trans ((k258 .r15 (by decide)).trans ((k255 .r15 (by decide)).trans ((k252 .r15 (by decide)).trans ((k249 .r15 (by decide)).trans ((k245 .r15 (by decide)).trans ((k242 .r15 (by decide)).trans ((k238 .r15 (by decide)).trans arg9))))))))))),
        ((congrArg Mem.read m271).trans ((congrArg Mem.read m268).trans ((congrArg Mem.read m265).trans ((congrArg Mem.read m261).trans ((congrArg Mem.read m258).trans ((congrArg Mem.read m255).trans ((congrArg Mem.read m252).trans ((congrArg Mem.read m249).trans ((congrArg Mem.read m245).trans ((congrArg Mem.read m242).trans ((congrArg Mem.read m238).trans mem)))))))))))⟩,
      (p238.join (p242.join (p245.join (p249.join (p252.join (p255.join (p258.join (p261.join (p265.join (p268.join p271))))))))))⟩
  · simp only [ite_eq_right ok]
    obtain ⟨s862,E271⟩ : ∃ t, t = step i271 s271 := ⟨_,rfl⟩
    have p271 := atom ha h271 (op:=i271) rfl (by change 277 ≤ 868;decide) E271 rfl rfl rfl .none rfl
    have flag271 : Cc.eval .b s271.flags = true := by
      rw [F268,((k265 .rdx (by decide)).trans ((k261 .rdx (by decide)).trans v258)),v265,below _ _ (vp.spaceLt he) (by simpa using vr.needLt (i:=32) (n:=1) (by decide) (Or.inr hp) (by decide))];exact decide_eq_true (Nat.lt_of_not_le ok)
    obtain ⟨T271,k271,_⟩ := jump271 ha h271.atPc h271.guard E271 true flag271
    obtain ⟨h862,m271⟩ := h271.same T271
    exact ⟨s862,⟨h862,
        ((congrArg (fun b => b.get .rbx) k271).trans ((congrArg (fun b => b.get .rbx) k268).trans ((k265 .rbx (by decide)).trans ((k261 .rbx (by decide)).trans ((k258 .rbx (by decide)).trans ((k255 .rbx (by decide)).trans ((k252 .rbx (by decide)).trans ((k249 .rbx (by decide)).trans ((k245 .rbx (by decide)).trans ((k242 .rbx (by decide)).trans ((k238 .rbx (by decide)).trans arg4))))))))))),
        ((congrArg (fun b => b.get .rbp) k271).trans ((congrArg (fun b => b.get .rbp) k268).trans ((k265 .rbp (by decide)).trans ((k261 .rbp (by decide)).trans ((k258 .rbp (by decide)).trans ((k255 .rbp (by decide)).trans ((k252 .rbp (by decide)).trans ((k249 .rbp (by decide)).trans ((k245 .rbp (by decide)).trans ((k242 .rbp (by decide)).trans ((k238 .rbp (by decide)).trans arg5))))))))))),
        ((congrArg (fun b => b.get .r12) k271).trans ((congrArg (fun b => b.get .r12) k268).trans ((k265 .r12 (by decide)).trans ((k261 .r12 (by decide)).trans ((k258 .r12 (by decide)).trans ((k255 .r12 (by decide)).trans ((k252 .r12 (by decide)).trans ((k249 .r12 (by decide)).trans ((k245 .r12 (by decide)).trans ((k242 .r12 (by decide)).trans ((k238 .r12 (by decide)).trans arg6))))))))))),
        ((congrArg (fun b => b.get .r13) k271).trans ((congrArg (fun b => b.get .r13) k268).trans ((k265 .r13 (by decide)).trans ((k261 .r13 (by decide)).trans ((k258 .r13 (by decide)).trans ((k255 .r13 (by decide)).trans ((k252 .r13 (by decide)).trans ((k249 .r13 (by decide)).trans ((k245 .r13 (by decide)).trans ((k242 .r13 (by decide)).trans ((k238 .r13 (by decide)).trans arg7))))))))))),
        ((congrArg (fun b => b.get .r14) k271).trans ((congrArg (fun b => b.get .r14) k268).trans ((k265 .r14 (by decide)).trans ((k261 .r14 (by decide)).trans ((k258 .r14 (by decide)).trans ((k255 .r14 (by decide)).trans ((k252 .r14 (by decide)).trans ((k249 .r14 (by decide)).trans ((k245 .r14 (by decide)).trans ((k242 .r14 (by decide)).trans ((k238 .r14 (by decide)).trans arg8))))))))))),
        ((congrArg (fun b => b.get .r15) k271).trans ((congrArg (fun b => b.get .r15) k268).trans ((k265 .r15 (by decide)).trans ((k261 .r15 (by decide)).trans ((k258 .r15 (by decide)).trans ((k255 .r15 (by decide)).trans ((k252 .r15 (by decide)).trans ((k249 .r15 (by decide)).trans ((k245 .r15 (by decide)).trans ((k242 .r15 (by decide)).trans ((k238 .r15 (by decide)).trans arg9))))))))))),
        ((congrArg Mem.read m271).trans ((congrArg Mem.read m268).trans ((congrArg Mem.read m265).trans ((congrArg Mem.read m261).trans ((congrArg Mem.read m258).trans ((congrArg Mem.read m255).trans ((congrArg Mem.read m252).trans ((congrArg Mem.read m249).trans ((congrArg Mem.read m245).trans ((congrArg Mem.read m242).trans ((congrArg Mem.read m238).trans mem)))))))))))⟩,
      (p238.join (p242.join (p245.join (p249.join (p252.join (p255.join (p258.join (p261.join (p265.join (p268.join p271))))))))))⟩

end Lantern.X86_64.BlockRoom

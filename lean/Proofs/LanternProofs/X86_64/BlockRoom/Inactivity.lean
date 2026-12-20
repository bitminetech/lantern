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

theorem blockInactivity (ha : admitted e m a) (he : Entry m a) :
    ∀ {s}, a.legacy → a.fork ≠ .phase0 → (backend e m a).inactivity s →
    ∃ t, (if a.room 40 8 a.extra then (backend e m a).execution t else (backend e m a).failed t) ∧ (backend e m a).segment s t (ticksInactivity a .x86_64) := by
  intro s277 hl hp hs
  obtain ⟨h277,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,arg9,mem⟩ := hs
  have vr := he.registry hl
  have vp := (vr.inactivity hp)
  have capacity : a.room 40 8 a.extra ↔ (a.count 40+a.extra)*8 ≤ a.space 40 := by simp [Args.room]
  simp only [capacity]
  obtain ⟨s281,E277⟩ : ∃ t, t = step i277 s277 := ⟨_,rfl⟩
  have L277 : s277.regs.get .r10 + 40 = addr (a.table+40) := by rw [arg2] <;> exact addrPlus _ 40
  have A277 : accessOf i277 s277 = [⟨false,addr (a.table+40),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i277,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L277
  have p277 := atom ha h277 (op:=i277) rfl (by change 281 ≤ 868;decide) E277 rfl rfl rfl (.read (a.table+40)) A277
  obtain ⟨T277,U277,k277⟩ := i277Write h277.atPc E277
  obtain ⟨h281,m277⟩ := h277.same T277
  have v277 : s281.regs.get .rcx = addr (a.field 40) := by rw [U277,L277,h277.read ha he (he.tableWord 40 (by decide) (by decide)) (he.layout 40 (by decide) (by decide))] <;> rfl
  obtain ⟨s284,E281⟩ : ∃ t, t = step i281 s281 := ⟨_,rfl⟩
  have p281 := atom ha h281 (op:=i281) rfl (by change 284 ≤ 868;decide) E281 rfl rfl rfl .none rfl
  obtain ⟨T281,U281,k281⟩ := i281Write h281.atPc E281
  obtain ⟨h284,m281⟩ := h281.same T281
  have v281 : s284.regs.get .rcx = addr (a.slot 40) := by rw [U281,v277,((k277 .rdi (by decide)).trans arg0),BitVec.add_comm,addrPlus] <;> rfl
  obtain ⟨s288,E284⟩ : ∃ t, t = step i284 s284 := ⟨_,rfl⟩
  have L284 : s284.regs.get .r10 + 48 = addr (a.table+48) := by rw [((k281 .r10 (by decide)).trans ((k277 .r10 (by decide)).trans arg2))] <;> exact addrPlus _ 48
  have A284 : accessOf i284 s284 = [⟨false,addr (a.table+48),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i284,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L284
  have p284 := atom ha h284 (op:=i284) rfl (by change 288 ≤ 868;decide) E284 rfl rfl rfl (.read (a.table+48)) A284
  obtain ⟨T284,U284,k284⟩ := i284Write h284.atPc E284
  obtain ⟨h288,m284⟩ := h284.same T284
  have v284 : s288.regs.get .rdx = addr (a.field 48) := by rw [U284,L284,h284.read ha he (he.tableWord 48 (by decide) (by decide)) (he.layout 48 (by decide) (by decide))] <;> rfl
  obtain ⟨s291,E288⟩ : ∃ t, t = step i288 s288 := ⟨_,rfl⟩
  have p288 := atom ha h288 (op:=i288) rfl (by change 291 ≤ 868;decide) E288 rfl rfl rfl .none rfl
  obtain ⟨T288,U288,k288⟩ := i288Write h288.atPc E288
  obtain ⟨h291,m288⟩ := h288.same T288
  have v288 : s291.regs.get .rdx = addr (a.slot 48) := by rw [U288,v284,((k284 .rdi (by decide)).trans ((k281 .rdi (by decide)).trans ((k277 .rdi (by decide)).trans arg0))),BitVec.add_comm,addrPlus] <;> rfl
  obtain ⟨s294,E291⟩ : ∃ t, t = step i291 s291 := ⟨_,rfl⟩
  have L291 : s291.regs.get .rdx = addr (a.slot 48) := by rw [v288]
  have A291 : accessOf i291 s291 = [⟨false,addr (a.slot 48),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i291,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L291
  have p291 := atom ha h291 (op:=i291) rfl (by change 294 ≤ 868;decide) E291 rfl rfl rfl (.read (a.slot 48)) A291
  obtain ⟨T291,U291,k291⟩ := i291Write h291.atPc E291
  obtain ⟨h294,m291⟩ := h291.same T291
  have v291 : s294.regs.get .rdx = addr (a.first 48) := by rw [U291,L291,h291.read ha he (vp.stop.word he) (vp.stop.value)] <;> rfl
  obtain ⟨s297,E294⟩ : ∃ t, t = step i294 s294 := ⟨_,rfl⟩
  have L294 : s294.regs.get .rcx = addr (a.slot 40) := by rw [((k291 .rcx (by decide)).trans ((k288 .rcx (by decide)).trans ((k284 .rcx (by decide)).trans v281)))]
  have A294 : accessOf i294 s294 = [⟨false,addr (a.slot 40),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i294,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L294
  have p294 := atom ha h294 (op:=i294) rfl (by change 297 ≤ 868;decide) E294 rfl rfl rfl (.read (a.slot 40)) A294
  obtain ⟨T294,U294,k294⟩ := i294Write h294.atPc E294
  obtain ⟨h297,m294⟩ := h294.same T294
  have v294 : s297.regs.get .rax = addr (a.first 40) := by rw [U294,L294,h294.read ha he (vp.start.word he) (vp.start.value)] <;> rfl
  obtain ⟨s300,E297⟩ : ∃ t, t = step i297 s297 := ⟨_,rfl⟩
  have p297 := atom ha h297 (op:=i297) rfl (by change 300 ≤ 868;decide) E297 rfl rfl rfl .none rfl
  obtain ⟨T297,U297,k297⟩ := i297Write h297.atPc E297
  obtain ⟨h300,m297⟩ := h297.same T297
  have v297 : s300.regs.get .rdx = addr (a.space 40) := by rw [U297,((k294 .rdx (by decide)).trans v291),v294,addrMinus (vp.ordered)] <;> rfl
  obtain ⟨s304,E300⟩ : ∃ t, t = step i300 s300 := ⟨_,rfl⟩
  have L300 : s300.regs.get .rcx + 8 = addr (a.slot 40+8) := by rw [((k297 .rcx (by decide)).trans ((k294 .rcx (by decide)).trans ((k291 .rcx (by decide)).trans ((k288 .rcx (by decide)).trans ((k284 .rcx (by decide)).trans v281)))))] <;> exact addrPlus _ 8
  have A300 : accessOf i300 s300 = [⟨false,addr (a.slot 40+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i300,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L300
  have p300 := atom ha h300 (op:=i300) rfl (by change 304 ≤ 868;decide) E300 rfl rfl rfl (.read (a.slot 40+8)) A300
  obtain ⟨T300,U300,k300⟩ := i300Write h300.atPc E300
  obtain ⟨h304,m300⟩ := h300.same T300
  have v300 : s304.regs.get .rax = addr (a.count 40) := by rw [U300,L300,h300.read ha he (vp.word he) (vp.count)] <;> rfl
  obtain ⟨s307,E304⟩ : ∃ t, t = step i304 s304 := ⟨_,rfl⟩
  have p304 := atom ha h304 (op:=i304) rfl (by change 307 ≤ 868;decide) E304 rfl rfl rfl .none rfl
  obtain ⟨T304,U304,k304⟩ := i304Write h304.atPc E304
  obtain ⟨h307,m304⟩ := h304.same T304
  have v304 : s307.regs.get .rax = addr (a.count 40+a.extra) := by rw [U304,v300,((k300 .r11 (by decide)).trans ((k297 .r11 (by decide)).trans ((k294 .r11 (by decide)).trans ((k291 .r11 (by decide)).trans ((k288 .r11 (by decide)).trans ((k284 .r11 (by decide)).trans ((k281 .r11 (by decide)).trans ((k277 .r11 (by decide)).trans arg3)))))))),addrPlus] <;> rfl
  obtain ⟨s312,E307⟩ : ∃ t, t = step i307 s307 := ⟨_,rfl⟩
  have p307 := atom ha h307 (op:=i307) rfl (by change 312 ≤ 868;decide) E307 rfl rfl rfl .none rfl
  obtain ⟨T307,U307,k307⟩ := i307Write h307.atPc E307
  obtain ⟨h312,m307⟩ := h307.same T307
  have v307 : s312.regs.get .rcx = addr (8) := by rw [U307] <;> rfl
  obtain ⟨s316,E312⟩ : ∃ t, t = step i312 s312 := ⟨_,rfl⟩
  have p312 := atom ha h312 (op:=i312) rfl (by change 316 ≤ 868;decide) E312 rfl rfl rfl .none rfl
  obtain ⟨T312,U312,k312⟩ := i312Write h312.atPc E312
  obtain ⟨h316,m312⟩ := h312.same T312
  have v312 : s316.regs.get .rax = addr ((a.count 40+a.extra)*8) := by rw [U312,((k307 .rax (by decide)).trans v304),v307,addrMul] <;> rfl
  obtain ⟨s319,E316⟩ : ∃ t, t = step i316 s316 := ⟨_,rfl⟩
  have p316 := atom ha h316 (op:=i316) rfl (by change 319 ≤ 868;decide) E316 rfl rfl rfl .none rfl
  obtain ⟨T316,F316,k316⟩ := i316Write h316.atPc E316
  obtain ⟨h319,m316⟩ := h316.same T316
  by_cases ok : (a.count 40+a.extra)*8 ≤ a.space 40
  · simp only [ite_eq_left ok]
    obtain ⟨s325,E319⟩ : ∃ t, t = step i319 s319 := ⟨_,rfl⟩
    have p319 := atom ha h319 (op:=i319) rfl (by change 325 ≤ 868;decide) E319 rfl rfl rfl .none rfl
    have flag319 : Cc.eval .b s319.flags = false := by
      rw [F316,((k312 .rdx (by decide)).trans ((k307 .rdx (by decide)).trans ((k304 .rdx (by decide)).trans ((k300 .rdx (by decide)).trans v297)))),v312,below _ _ (vp.spaceLt he) (vr.needLt (i:=40) (n:=8) (by decide) (Or.inr hp) (by decide))];exact decide_eq_false (Nat.not_lt.mpr ok)
    obtain ⟨T319,k319,_⟩ := jump319 ha h319.atPc h319.guard E319 false flag319
    obtain ⟨h325,m319⟩ := h319.same T319
    exact ⟨s325,⟨h325,
        ((congrArg (fun b => b.get .rdi) k319).trans ((congrArg (fun b => b.get .rdi) k316).trans ((k312 .rdi (by decide)).trans ((k307 .rdi (by decide)).trans ((k304 .rdi (by decide)).trans ((k300 .rdi (by decide)).trans ((k297 .rdi (by decide)).trans ((k294 .rdi (by decide)).trans ((k291 .rdi (by decide)).trans ((k288 .rdi (by decide)).trans ((k284 .rdi (by decide)).trans ((k281 .rdi (by decide)).trans ((k277 .rdi (by decide)).trans arg0))))))))))))),
        ((congrArg (fun b => b.get .rsi) k319).trans ((congrArg (fun b => b.get .rsi) k316).trans ((k312 .rsi (by decide)).trans ((k307 .rsi (by decide)).trans ((k304 .rsi (by decide)).trans ((k300 .rsi (by decide)).trans ((k297 .rsi (by decide)).trans ((k294 .rsi (by decide)).trans ((k291 .rsi (by decide)).trans ((k288 .rsi (by decide)).trans ((k284 .rsi (by decide)).trans ((k281 .rsi (by decide)).trans ((k277 .rsi (by decide)).trans arg1))))))))))))),
        ((congrArg (fun b => b.get .r10) k319).trans ((congrArg (fun b => b.get .r10) k316).trans ((k312 .r10 (by decide)).trans ((k307 .r10 (by decide)).trans ((k304 .r10 (by decide)).trans ((k300 .r10 (by decide)).trans ((k297 .r10 (by decide)).trans ((k294 .r10 (by decide)).trans ((k291 .r10 (by decide)).trans ((k288 .r10 (by decide)).trans ((k284 .r10 (by decide)).trans ((k281 .r10 (by decide)).trans ((k277 .r10 (by decide)).trans arg2))))))))))))),
        ((congrArg (fun b => b.get .r11) k319).trans ((congrArg (fun b => b.get .r11) k316).trans ((k312 .r11 (by decide)).trans ((k307 .r11 (by decide)).trans ((k304 .r11 (by decide)).trans ((k300 .r11 (by decide)).trans ((k297 .r11 (by decide)).trans ((k294 .r11 (by decide)).trans ((k291 .r11 (by decide)).trans ((k288 .r11 (by decide)).trans ((k284 .r11 (by decide)).trans ((k281 .r11 (by decide)).trans ((k277 .r11 (by decide)).trans arg3))))))))))))),
        ((congrArg (fun b => b.get .rbx) k319).trans ((congrArg (fun b => b.get .rbx) k316).trans ((k312 .rbx (by decide)).trans ((k307 .rbx (by decide)).trans ((k304 .rbx (by decide)).trans ((k300 .rbx (by decide)).trans ((k297 .rbx (by decide)).trans ((k294 .rbx (by decide)).trans ((k291 .rbx (by decide)).trans ((k288 .rbx (by decide)).trans ((k284 .rbx (by decide)).trans ((k281 .rbx (by decide)).trans ((k277 .rbx (by decide)).trans arg4))))))))))))),
        ((congrArg (fun b => b.get .rbp) k319).trans ((congrArg (fun b => b.get .rbp) k316).trans ((k312 .rbp (by decide)).trans ((k307 .rbp (by decide)).trans ((k304 .rbp (by decide)).trans ((k300 .rbp (by decide)).trans ((k297 .rbp (by decide)).trans ((k294 .rbp (by decide)).trans ((k291 .rbp (by decide)).trans ((k288 .rbp (by decide)).trans ((k284 .rbp (by decide)).trans ((k281 .rbp (by decide)).trans ((k277 .rbp (by decide)).trans arg5))))))))))))),
        ((congrArg (fun b => b.get .r12) k319).trans ((congrArg (fun b => b.get .r12) k316).trans ((k312 .r12 (by decide)).trans ((k307 .r12 (by decide)).trans ((k304 .r12 (by decide)).trans ((k300 .r12 (by decide)).trans ((k297 .r12 (by decide)).trans ((k294 .r12 (by decide)).trans ((k291 .r12 (by decide)).trans ((k288 .r12 (by decide)).trans ((k284 .r12 (by decide)).trans ((k281 .r12 (by decide)).trans ((k277 .r12 (by decide)).trans arg6))))))))))))),
        ((congrArg (fun b => b.get .r13) k319).trans ((congrArg (fun b => b.get .r13) k316).trans ((k312 .r13 (by decide)).trans ((k307 .r13 (by decide)).trans ((k304 .r13 (by decide)).trans ((k300 .r13 (by decide)).trans ((k297 .r13 (by decide)).trans ((k294 .r13 (by decide)).trans ((k291 .r13 (by decide)).trans ((k288 .r13 (by decide)).trans ((k284 .r13 (by decide)).trans ((k281 .r13 (by decide)).trans ((k277 .r13 (by decide)).trans arg7))))))))))))),
        ((congrArg (fun b => b.get .r14) k319).trans ((congrArg (fun b => b.get .r14) k316).trans ((k312 .r14 (by decide)).trans ((k307 .r14 (by decide)).trans ((k304 .r14 (by decide)).trans ((k300 .r14 (by decide)).trans ((k297 .r14 (by decide)).trans ((k294 .r14 (by decide)).trans ((k291 .r14 (by decide)).trans ((k288 .r14 (by decide)).trans ((k284 .r14 (by decide)).trans ((k281 .r14 (by decide)).trans ((k277 .r14 (by decide)).trans arg8))))))))))))),
        ((congrArg (fun b => b.get .r15) k319).trans ((congrArg (fun b => b.get .r15) k316).trans ((k312 .r15 (by decide)).trans ((k307 .r15 (by decide)).trans ((k304 .r15 (by decide)).trans ((k300 .r15 (by decide)).trans ((k297 .r15 (by decide)).trans ((k294 .r15 (by decide)).trans ((k291 .r15 (by decide)).trans ((k288 .r15 (by decide)).trans ((k284 .r15 (by decide)).trans ((k281 .r15 (by decide)).trans ((k277 .r15 (by decide)).trans arg9))))))))))))),
        ((congrArg Mem.read m319).trans ((congrArg Mem.read m316).trans ((congrArg Mem.read m312).trans ((congrArg Mem.read m307).trans ((congrArg Mem.read m304).trans ((congrArg Mem.read m300).trans ((congrArg Mem.read m297).trans ((congrArg Mem.read m294).trans ((congrArg Mem.read m291).trans ((congrArg Mem.read m288).trans ((congrArg Mem.read m284).trans ((congrArg Mem.read m281).trans ((congrArg Mem.read m277).trans mem)))))))))))))⟩,
      (p277.join (p281.join (p284.join (p288.join (p291.join (p294.join (p297.join (p300.join (p304.join (p307.join (p312.join (p316.join p319))))))))))))⟩
  · simp only [ite_eq_right ok]
    obtain ⟨s862,E319⟩ : ∃ t, t = step i319 s319 := ⟨_,rfl⟩
    have p319 := atom ha h319 (op:=i319) rfl (by change 325 ≤ 868;decide) E319 rfl rfl rfl .none rfl
    have flag319 : Cc.eval .b s319.flags = true := by
      rw [F316,((k312 .rdx (by decide)).trans ((k307 .rdx (by decide)).trans ((k304 .rdx (by decide)).trans ((k300 .rdx (by decide)).trans v297)))),v312,below _ _ (vp.spaceLt he) (vr.needLt (i:=40) (n:=8) (by decide) (Or.inr hp) (by decide))];exact decide_eq_true (Nat.lt_of_not_le ok)
    obtain ⟨T319,k319,_⟩ := jump319 ha h319.atPc h319.guard E319 true flag319
    obtain ⟨h862,m319⟩ := h319.same T319
    exact ⟨s862,⟨h862,
        ((congrArg (fun b => b.get .rbx) k319).trans ((congrArg (fun b => b.get .rbx) k316).trans ((k312 .rbx (by decide)).trans ((k307 .rbx (by decide)).trans ((k304 .rbx (by decide)).trans ((k300 .rbx (by decide)).trans ((k297 .rbx (by decide)).trans ((k294 .rbx (by decide)).trans ((k291 .rbx (by decide)).trans ((k288 .rbx (by decide)).trans ((k284 .rbx (by decide)).trans ((k281 .rbx (by decide)).trans ((k277 .rbx (by decide)).trans arg4))))))))))))),
        ((congrArg (fun b => b.get .rbp) k319).trans ((congrArg (fun b => b.get .rbp) k316).trans ((k312 .rbp (by decide)).trans ((k307 .rbp (by decide)).trans ((k304 .rbp (by decide)).trans ((k300 .rbp (by decide)).trans ((k297 .rbp (by decide)).trans ((k294 .rbp (by decide)).trans ((k291 .rbp (by decide)).trans ((k288 .rbp (by decide)).trans ((k284 .rbp (by decide)).trans ((k281 .rbp (by decide)).trans ((k277 .rbp (by decide)).trans arg5))))))))))))),
        ((congrArg (fun b => b.get .r12) k319).trans ((congrArg (fun b => b.get .r12) k316).trans ((k312 .r12 (by decide)).trans ((k307 .r12 (by decide)).trans ((k304 .r12 (by decide)).trans ((k300 .r12 (by decide)).trans ((k297 .r12 (by decide)).trans ((k294 .r12 (by decide)).trans ((k291 .r12 (by decide)).trans ((k288 .r12 (by decide)).trans ((k284 .r12 (by decide)).trans ((k281 .r12 (by decide)).trans ((k277 .r12 (by decide)).trans arg6))))))))))))),
        ((congrArg (fun b => b.get .r13) k319).trans ((congrArg (fun b => b.get .r13) k316).trans ((k312 .r13 (by decide)).trans ((k307 .r13 (by decide)).trans ((k304 .r13 (by decide)).trans ((k300 .r13 (by decide)).trans ((k297 .r13 (by decide)).trans ((k294 .r13 (by decide)).trans ((k291 .r13 (by decide)).trans ((k288 .r13 (by decide)).trans ((k284 .r13 (by decide)).trans ((k281 .r13 (by decide)).trans ((k277 .r13 (by decide)).trans arg7))))))))))))),
        ((congrArg (fun b => b.get .r14) k319).trans ((congrArg (fun b => b.get .r14) k316).trans ((k312 .r14 (by decide)).trans ((k307 .r14 (by decide)).trans ((k304 .r14 (by decide)).trans ((k300 .r14 (by decide)).trans ((k297 .r14 (by decide)).trans ((k294 .r14 (by decide)).trans ((k291 .r14 (by decide)).trans ((k288 .r14 (by decide)).trans ((k284 .r14 (by decide)).trans ((k281 .r14 (by decide)).trans ((k277 .r14 (by decide)).trans arg8))))))))))))),
        ((congrArg (fun b => b.get .r15) k319).trans ((congrArg (fun b => b.get .r15) k316).trans ((k312 .r15 (by decide)).trans ((k307 .r15 (by decide)).trans ((k304 .r15 (by decide)).trans ((k300 .r15 (by decide)).trans ((k297 .r15 (by decide)).trans ((k294 .r15 (by decide)).trans ((k291 .r15 (by decide)).trans ((k288 .r15 (by decide)).trans ((k284 .r15 (by decide)).trans ((k281 .r15 (by decide)).trans ((k277 .r15 (by decide)).trans arg9))))))))))))),
        ((congrArg Mem.read m319).trans ((congrArg Mem.read m316).trans ((congrArg Mem.read m312).trans ((congrArg Mem.read m307).trans ((congrArg Mem.read m304).trans ((congrArg Mem.read m300).trans ((congrArg Mem.read m297).trans ((congrArg Mem.read m294).trans ((congrArg Mem.read m291).trans ((congrArg Mem.read m288).trans ((congrArg Mem.read m284).trans ((congrArg Mem.read m281).trans ((congrArg Mem.read m277).trans mem)))))))))))))⟩,
      (p277.join (p281.join (p284.join (p288.join (p291.join (p294.join (p297.join (p300.join (p304.join (p307.join (p312.join (p316.join p319))))))))))))⟩

end Lantern.X86_64.BlockRoom

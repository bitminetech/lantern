import LanternProofs.X86_64.StateCopySize.Scalar
import LanternProofs.X86_64.AttestationScore.Stack
namespace Lantern.X86_64.AttestationScore

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.AttestationScore Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open Lantern.Proofs.X86_64.lantern_node_eth1_check
  (slot sp retAddr push pop subSp addSp moveSp pushState popState pushStep popStep subStep addStep
    savedWords frameMemory frameWord frameReturnWord stackHeight addrSlot writeOutside)

variable {e : Env} {m : Memory} {a : Args} {s b : Cpu} {i : Nat}

open Lantern.Proofs.X86_64.lantern_node_eth1_check
  (putRegSame putRegOther setRegSame setRegOther setSp put returned retStep retInst)


open Lantern.X86_64.StateCopySize (mulExact)

theorem i0Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i0 s) :
    At e b (i+7) mem ∧
    b.regs.get .r8 = (s.mem.readSize .q (s.regs.get .rdi + 264)) ∧
    ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 7 = e.base + addr (i+7) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i0,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i7Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i7 s) :
    At e b (i+3) mem ∧
    b.regs.get .r8 = (s.regs.get .r8) + (s.regs.get .rdi) ∧
    ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 3 = e.base + addr (i+3) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i7,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i10Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i10 s) :
    At e b (i+3) mem ∧
    b.regs.get .r9 = (s.mem.readSize .q (s.regs.get .rsi)) ∧
    ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 3 = e.base + addr (i+3) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i10,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i13Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i13 s) :
    At e b (i+3) mem ∧
    b.regs.get .r9 = (s.regs.get .r9) + (s.regs.get .r8) ∧
    ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 3 = e.base + addr (i+3) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i13,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i16Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i16 s) :
    At e b (i+4) mem ∧
    b.regs.get .r9 = (s.mem.readSize .q (s.regs.get .r9 + 64)) ∧
    ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 4 = e.base + addr (i+4) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i16,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i20Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i20 s) :
    At e b (i+7) mem ∧
    b.regs.get .rcx = (s.mem.readSize .q (s.regs.get .rdi + 280)) ∧
    ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 7 = e.base + addr (i+7) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i20,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i27Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i27 s) :
    At e b (i+3) mem ∧
    b.regs.get .rcx = (s.regs.get .rcx) + (s.regs.get .rdi) ∧
    ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 3 = e.base + addr (i+3) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i27,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i30Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i30 s) :
    At e b (i+7) mem ∧
    b.regs.get .r10 = (s.mem.readSize .q (s.regs.get .rdi + 288)) ∧
    ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 7 = e.base + addr (i+7) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i30,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i37Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i37 s) :
    At e b (i+3) mem ∧
    b.regs.get .r10 = (s.regs.get .r10) + (s.regs.get .r10) ∧
    ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 3 = e.base + addr (i+3) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i37,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i40Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i40 s) :
    At e b (i+6) mem ∧
    b.regs.get .r11 = (0 : Val) ∧
    ∀ g, g ≠ .r11 → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 6 = e.base + addr (i+6) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i40,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_,?_⟩
  · simp [Cpu.setReg,Value.writeView,Cpu.getReg,Value.trunc,Regs.get_set_same] <;> try rfl
  · intro g hg; cases g <;> first | rfl | exact (hg rfl).elim
theorem i46Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i46 s) :
    At e b (i+4) mem ∧
    b.flags = Flags.sub .q (s.regs.get .r10) (2 : Val) s.flags ∧
    b.regs = s.regs := by
  have pc : s.rip + addr 4 = e.base + addr (i+4) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i46,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  first | exact ⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩ | exact ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,rfl⟩ | exact ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,rfl,rfl⟩

theorem jump50 {s t : Cpu}
    {mem : Mem} (ha : admitted e m a) (h : At e s 50 mem) (M : Guard e.cpu.mem.read a mem.read) (ht : t = step i50 s)
    (taken : Bool) (flag : Cc.eval .b s.flags = taken) :
    At e t (if taken then 283 else 56) mem ∧ t.regs = s.regs ∧ t.flags = s.flags := by
  have fall : s.rip + addr 6 = e.base + addr 56 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 6 + (227) = e.base + addr 283 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 6 + (227)) = true := by
    rw [jump]
    exact ((loaded ha h M).2 ⟨283,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if taken then e.base+addr 283 else e.base+addr 56} := by
    rw [ht,i50,step_jcc .b _ h.live (fun _ => canon)]
    simp only [flag,show BitVec.ofNat 64 6 = addr 6 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨?_,h.sp,h.live,h.memory,?_,h.df⟩,rfl,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp


theorem i56Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i56 s) :
    At e b (i+4) mem ∧
    b.regs.get .rax = (s.mem.readSize .q (s.regs.get .rcx + 24)) ∧
    ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 4 = e.base + addr (i+4) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i56,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i60Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i60 s) :
    At e b (i+4) mem ∧
    b.regs.get .rax = (s.regs.get .rax) &&& (3 : Val) ∧
    ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 4 = e.base + addr (i+4) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i60,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i64Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i64 s) :
    At e b (i+4) mem ∧
    b.flags = Flags.sub .q (s.regs.get .rax) (1 : Val) s.flags ∧
    b.regs = s.regs := by
  have pc : s.rip + addr 4 = e.base + addr (i+4) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i64,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  first | exact ⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩ | exact ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,rfl⟩ | exact ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,rfl,rfl⟩

theorem jump68 {s t : Cpu}
    {mem : Mem} (ha : admitted e m a) (h : At e s 68 mem) (M : Guard e.cpu.mem.read a mem.read) (ht : t = step i68 s)
    (taken : Bool) (flag : Cc.eval .ne s.flags = taken) :
    At e t (if taken then 270 else 74) mem ∧ t.regs = s.regs ∧ t.flags = s.flags := by
  have fall : s.rip + addr 6 = e.base + addr 74 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 6 + (196) = e.base + addr 270 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 6 + (196)) = true := by
    rw [jump]
    exact ((loaded ha h M).2 ⟨270,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if taken then e.base+addr 270 else e.base+addr 74} := by
    rw [ht,i68,step_jcc .ne _ h.live (fun _ => canon)]
    simp only [flag,show BitVec.ofNat 64 6 = addr 6 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨?_,h.sp,h.live,h.memory,?_,h.df⟩,rfl,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp


theorem i74Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i74 s) :
    At e b (i+4) mem ∧
    b.regs.get .rax = (s.mem.readSize .q (s.regs.get .rcx + 8)) ∧
    ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 4 = e.base + addr (i+4) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i74,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i78Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i78 s) :
    At e b (i+4) mem ∧
    b.flags = Flags.sub .q (s.regs.get .rax) (18446744073709551615 : Val) s.flags ∧
    b.regs = s.regs := by
  have pc : s.rip + addr 4 = e.base + addr (i+4) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i78,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  first | exact ⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩ | exact ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,rfl⟩ | exact ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,rfl,rfl⟩

theorem jump82 {s t : Cpu}
    {mem : Mem} (ha : admitted e m a) (h : At e s 82 mem) (M : Guard e.cpu.mem.read a mem.read) (ht : t = step i82 s)
    (taken : Bool) (flag : Cc.eval .e s.flags = taken) :
    At e t (if taken then 270 else 88) mem ∧ t.regs = s.regs ∧ t.flags = s.flags := by
  have fall : s.rip + addr 6 = e.base + addr 88 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 6 + (182) = e.base + addr 270 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 6 + (182)) = true := by
    rw [jump]
    exact ((loaded ha h M).2 ⟨270,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if taken then e.base+addr 270 else e.base+addr 88} := by
    rw [ht,i82,step_jcc .e _ h.live (fun _ => canon)]
    simp only [flag,show BitVec.ofNat 64 6 = addr 6 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨?_,h.sp,h.live,h.memory,?_,h.df⟩,rfl,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp


theorem i88Write (pr : Preset) {mem : Mem}
    (h : At e s i mem) (hb : b = step (i88 pr) s) :
    At e b (i+7) mem ∧
    b.regs.get .rax = (s.regs.get .rax) * addr (stride pr) ∧
    ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 7 = e.base + addr (i+7) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  cases pr <;> (
  simp [X86.step,i88,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    imulrEncodable,mulExact,stride,show (Size.q != Size.b) = true from rfl,trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  first | apply And.intro rfl | skip
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem i95Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i95 s) :
    At e b (i+3) mem ∧
    b.regs.get .rax = (s.regs.get .rax) + (s.regs.get .r8) ∧
    ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 3 = e.base + addr (i+3) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i95,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i98Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i98 s) :
    At e b (i+4) mem ∧
    b.regs.get .rdi = (s.mem.readSize .q (s.regs.get .rsi + 8)) ∧
    ∀ g, g ≠ .rdi → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 4 = e.base + addr (i+4) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i98,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i102Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i102 s) :
    At e b (i+4) mem ∧
    b.flags = Flags.sub .q (s.regs.get .rdi) (3 : Val) s.flags ∧
    b.regs = s.regs := by
  have pc : s.rip + addr 4 = e.base + addr (i+4) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i102,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  first | exact ⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩ | exact ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,rfl⟩ | exact ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,rfl,rfl⟩

theorem jump106 {s t : Cpu}
    {mem : Mem} (ha : admitted e m a) (h : At e s 106 mem) (M : Guard e.cpu.mem.read a mem.read) (ht : t = step i106 s)
    (taken : Bool) (flag : Cc.eval .e s.flags = taken) :
    At e t (if taken then 167 else 108) mem ∧ t.regs = s.regs ∧ t.flags = s.flags := by
  have fall : s.rip + addr 2 = e.base + addr 108 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (59) = e.base + addr 167 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (59)) = true := by
    rw [jump]
    exact ((loaded ha h M).2 ⟨167,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if taken then e.base+addr 167 else e.base+addr 108} := by
    rw [ht,i106,step_jcc .e _ h.live (fun _ => canon)]
    simp only [flag,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨?_,h.sp,h.live,h.memory,?_,h.df⟩,rfl,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp


theorem i108Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i108 s) :
    At e b (i+7) mem ∧
    b.regs.get .rdi = (s.mem.readSize .q (s.regs.get .rax + 264)) ∧
    ∀ g, g ≠ .rdi → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 7 = e.base + addr (i+7) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i108,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i115Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i115 s) :
    At e b (i+4) mem ∧
    b.flags = Flags.sub .q (s.regs.get .rdi) (18446744073709551615 : Val) s.flags ∧
    b.regs = s.regs := by
  have pc : s.rip + addr 4 = e.base + addr (i+4) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i115,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  first | exact ⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩ | exact ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,rfl⟩ | exact ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,rfl,rfl⟩

theorem jump119 {s t : Cpu}
    {mem : Mem} (ha : admitted e m a) (h : At e s 119 mem) (M : Guard e.cpu.mem.read a mem.read) (ht : t = step i119 s)
    (taken : Bool) (flag : Cc.eval .e s.flags = taken) :
    At e t (if taken then 144 else 121) mem ∧ t.regs = s.regs ∧ t.flags = s.flags := by
  have fall : s.rip + addr 2 = e.base + addr 121 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (23) = e.base + addr 144 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (23)) = true := by
    rw [jump]
    exact ((loaded ha h M).2 ⟨144,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if taken then e.base+addr 144 else e.base+addr 121} := by
    rw [ht,i119,step_jcc .e _ h.live (fun _ => canon)]
    simp only [flag,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨?_,h.sp,h.live,h.memory,?_,h.df⟩,rfl,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp


theorem i121Write (pr : Preset) {mem : Mem}
    (h : At e s i mem) (hb : b = step (i121 pr) s) :
    At e b (i+7) mem ∧
    b.regs.get .rdi = (s.regs.get .rdi) * addr (stride pr) ∧
    ∀ g, g ≠ .rdi → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 7 = e.base + addr (i+7) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  cases pr <;> (
  simp [X86.step,i121,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    imulrEncodable,mulExact,stride,show (Size.q != Size.b) = true from rfl,trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  first | apply And.intro rfl | skip
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem i128Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i128 s) :
    At e b (i+3) mem ∧
    b.regs.get .rdi = (s.regs.get .rdi) + (s.regs.get .r8) ∧
    ∀ g, g ≠ .rdi → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 3 = e.base + addr (i+3) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i128,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i131Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i131 s) :
    At e b (i+7) mem ∧
    b.regs.get .rdi = (s.mem.readSize .q (s.regs.get .rdi + 208)) ∧
    ∀ g, g ≠ .rdi → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 7 = e.base + addr (i+7) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i131,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i138Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i138 s) :
    At e b (i+4) mem ∧
    b.flags = Flags.sub .q (s.regs.get .rdi) (1 : Val) s.flags ∧
    b.regs = s.regs := by
  have pc : s.rip + addr 4 = e.base + addr (i+4) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i138,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  first | exact ⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩ | exact ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,rfl⟩ | exact ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,rfl,rfl⟩

theorem jump142 {s t : Cpu}
    {mem : Mem} (ha : admitted e m a) (h : At e s 142 mem) (M : Guard e.cpu.mem.read a mem.read) (ht : t = step i142 s)
    (taken : Bool) (flag : Cc.eval .e s.flags = taken) :
    At e t (if taken then 270 else 144) mem ∧ t.regs = s.regs ∧ t.flags = s.flags := by
  have fall : s.rip + addr 2 = e.base + addr 144 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (126) = e.base + addr 270 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (126)) = true := by
    rw [jump]
    exact ((loaded ha h M).2 ⟨270,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if taken then e.base+addr 270 else e.base+addr 144} := by
    rw [ht,i142,step_jcc .e _ h.live (fun _ => canon)]
    simp only [flag,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨?_,h.sp,h.live,h.memory,?_,h.df⟩,rfl,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp


theorem i144Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i144 s) :
    At e b (i+4) mem ∧
    b.regs.get .rdi = (s.mem.readSize .q (s.regs.get .rax + 64)) ∧
    ∀ g, g ≠ .rdi → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 4 = e.base + addr (i+4) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i144,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i148Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i148 s) :
    At e b (i+3) mem ∧
    b.flags = Flags.sub .q (s.regs.get .rdi) (s.mem.readSize .q (s.regs.get .rcx)) s.flags ∧
    b.regs = s.regs := by
  have pc : s.rip + addr 3 = e.base + addr (i+3) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i148,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  first | exact ⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩ | exact ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,rfl⟩ | exact ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,rfl,rfl⟩

theorem jump151 {s t : Cpu}
    {mem : Mem} (ha : admitted e m a) (h : At e s 151 mem) (M : Guard e.cpu.mem.read a mem.read) (ht : t = step i151 s)
    (taken : Bool) (flag : Cc.eval .ae s.flags = taken) :
    At e t (if taken then 194 else 153) mem ∧ t.regs = s.regs ∧ t.flags = s.flags := by
  have fall : s.rip + addr 2 = e.base + addr 153 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (41) = e.base + addr 194 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (41)) = true := by
    rw [jump]
    exact ((loaded ha h M).2 ⟨194,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if taken then e.base+addr 194 else e.base+addr 153} := by
    rw [ht,i151,step_jcc .ae _ h.live (fun _ => canon)]
    simp only [flag,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨?_,h.sp,h.live,h.memory,?_,h.df⟩,rfl,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp


theorem i153Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i153 s) :
    At e b (i+4) mem ∧
    b.regs.get .rdi = (s.mem.readSize .q (s.regs.get .rcx + 24)) ∧
    ∀ g, g ≠ .rdi → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 4 = e.base + addr (i+4) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i153,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i157Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i157 s) :
    At e b (i+4) mem ∧
    b.regs.get .rdi = (s.regs.get .rdi) &&& (8 : Val) ∧
    ∀ g, g ≠ .rdi → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 4 = e.base + addr (i+4) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i157,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i161Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i161 s) :
    At e b (i+4) mem ∧
    b.flags = Flags.sub .q (s.regs.get .rdi) (0 : Val) s.flags ∧
    b.regs = s.regs := by
  have pc : s.rip + addr 4 = e.base + addr (i+4) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i161,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  first | exact ⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩ | exact ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,rfl⟩ | exact ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,rfl,rfl⟩

theorem jump165 {s t : Cpu}
    {mem : Mem} (ha : admitted e m a) (h : At e s 165 mem) (M : Guard e.cpu.mem.read a mem.read) (ht : t = step i165 s)
    (taken : Bool) (flag : Cc.eval .e s.flags = taken) :
    At e t (if taken then 187 else 167) mem ∧ t.regs = s.regs ∧ t.flags = s.flags := by
  have fall : s.rip + addr 2 = e.base + addr 167 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (20) = e.base + addr 187 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (20)) = true := by
    rw [jump]
    exact ((loaded ha h M).2 ⟨187,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if taken then e.base+addr 187 else e.base+addr 167} := by
    rw [ht,i165,step_jcc .e _ h.live (fun _ => canon)]
    simp only [flag,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨?_,h.sp,h.live,h.memory,?_,h.df⟩,rfl,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp


theorem i167Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i167 s) :
    At e b (i+7) mem ∧
    b.regs.get .rdi = (s.mem.readSize .q (s.regs.get .rax + 208)) ∧
    ∀ g, g ≠ .rdi → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 7 = e.base + addr (i+7) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i167,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i174Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i174 s) :
    At e b (i+4) mem ∧
    b.flags = Flags.sub .q (s.regs.get .rdi) (1 : Val) s.flags ∧
    b.regs = s.regs := by
  have pc : s.rip + addr 4 = e.base + addr (i+4) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i174,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  first | exact ⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩ | exact ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,rfl⟩ | exact ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,rfl,rfl⟩

theorem jump178 {s t : Cpu}
    {mem : Mem} (ha : admitted e m a) (h : At e s 178 mem) (M : Guard e.cpu.mem.read a mem.read) (ht : t = step i178 s)
    (taken : Bool) (flag : Cc.eval .e s.flags = taken) :
    At e t (if taken then 270 else 180) mem ∧ t.regs = s.regs ∧ t.flags = s.flags := by
  have fall : s.rip + addr 2 = e.base + addr 180 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (90) = e.base + addr 270 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (90)) = true := by
    rw [jump]
    exact ((loaded ha h M).2 ⟨270,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if taken then e.base+addr 270 else e.base+addr 180} := by
    rw [ht,i178,step_jcc .e _ h.live (fun _ => canon)]
    simp only [flag,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨?_,h.sp,h.live,h.memory,?_,h.df⟩,rfl,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp


theorem i180Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i180 s) :
    At e b (i+5) mem ∧
    b.regs.get .rdi = (1 : Val) ∧
    ∀ g, g ≠ .rdi → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 5 = e.base + addr (i+5) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i180,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_,?_⟩
  · simp [Cpu.setReg,Value.writeView,Cpu.getReg,Value.trunc,Regs.get_set_same] <;> try rfl
  · intro g hg; cases g <;> first | rfl | exact (hg rfl).elim
theorem jump185 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    {mem : Mem} (ha : admitted e m a) (h : At e s 185 mem) (M : Guard e.cpu.mem.read a mem.read) (ht : t = step i185 s) :
    At e t 199 mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (12) = e.base + addr 199 := by
    rw [h.pc,BitVec.add_assoc,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (12)) = true := by
    rw [jump]
    exact ((loaded ha h M).2 ⟨199,by rw [bodySize]; decide⟩).1
  have live : Live s := h.live
  rw [ht,i185,step_jmp_rel (12) live canon]
  refine ⟨⟨jump,h.sp,h.live,h.memory,?_,h.df⟩,rfl⟩
  rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
  exact h.fp



theorem i187Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i187 s) :
    At e b (i+5) mem ∧
    b.regs.get .rdi = (0 : Val) ∧
    ∀ g, g ≠ .rdi → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 5 = e.base + addr (i+5) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i187,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_,?_⟩
  · simp [Cpu.setReg,Value.writeView,Cpu.getReg,Value.trunc,Regs.get_set_same] <;> try rfl
  · intro g hg; cases g <;> first | rfl | exact (hg rfl).elim
theorem jump192 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    {mem : Mem} (ha : admitted e m a) (h : At e s 192 mem) (M : Guard e.cpu.mem.read a mem.read) (ht : t = step i192 s) :
    At e t 199 mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (5) = e.base + addr 199 := by
    rw [h.pc,BitVec.add_assoc,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (5)) = true := by
    rw [jump]
    exact ((loaded ha h M).2 ⟨199,by rw [bodySize]; decide⟩).1
  have live : Live s := h.live
  rw [ht,i192,step_jmp_rel (5) live canon]
  refine ⟨⟨jump,h.sp,h.live,h.memory,?_,h.df⟩,rfl⟩
  rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
  exact h.fp



theorem i194Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i194 s) :
    At e b (i+5) mem ∧
    b.regs.get .rdi = (2 : Val) ∧
    ∀ g, g ≠ .rdi → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 5 = e.base + addr (i+5) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i194,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_,?_⟩
  · simp [Cpu.setReg,Value.writeView,Cpu.getReg,Value.trunc,Regs.get_set_same] <;> try rfl
  · intro g hg; cases g <;> first | rfl | exact (hg rfl).elim
theorem i199Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i199 s) :
    At e b (i+4) mem ∧
    b.flags = Flags.sub .q (s.regs.get .r9) (s.mem.readSize .q (s.regs.get .rax + 64)) s.flags ∧
    b.regs = s.regs := by
  have pc : s.rip + addr 4 = e.base + addr (i+4) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i199,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  first | exact ⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩ | exact ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,rfl⟩ | exact ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,rfl,rfl⟩

theorem jump203 {s t : Cpu}
    {mem : Mem} (ha : admitted e m a) (h : At e s 203 mem) (M : Guard e.cpu.mem.read a mem.read) (ht : t = step i203 s)
    (taken : Bool) (flag : Cc.eval .ae s.flags = taken) :
    At e t (if taken then 234 else 205) mem ∧ t.regs = s.regs ∧ t.flags = s.flags := by
  have fall : s.rip + addr 2 = e.base + addr 205 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (29) = e.base + addr 234 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (29)) = true := by
    rw [jump]
    exact ((loaded ha h M).2 ⟨234,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if taken then e.base+addr 234 else e.base+addr 205} := by
    rw [ht,i203,step_jcc .ae _ h.live (fun _ => canon)]
    simp only [flag,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨?_,h.sp,h.live,h.memory,?_,h.df⟩,rfl,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp


theorem i205Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i205 s) :
    At e b (i+7) mem ∧
    b.regs.get .rdi = (s.mem.readSize .q (s.regs.get .rax + 256)) ∧
    ∀ g, g ≠ .rdi → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 7 = e.base + addr (i+7) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i205,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i212Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i212 s) :
    At e b (i+4) mem ∧
    b.regs.get .rax = (s.mem.readSize .q (s.regs.get .rax + 80)) ∧
    ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 4 = e.base + addr (i+4) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i212,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i216Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i216 s) :
    At e b (i+4) mem ∧
    b.flags = Flags.sub .q (s.regs.get .rax) (18446744073709551615 : Val) s.flags ∧
    b.regs = s.regs := by
  have pc : s.rip + addr 4 = e.base + addr (i+4) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i216,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  first | exact ⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩ | exact ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,rfl⟩ | exact ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,rfl,rfl⟩

theorem jump220 {s t : Cpu}
    {mem : Mem} (ha : admitted e m a) (h : At e s 220 mem) (M : Guard e.cpu.mem.read a mem.read) (ht : t = step i220 s)
    (taken : Bool) (flag : Cc.eval .e s.flags = taken) :
    At e t (if taken then 300 else 222) mem ∧ t.regs = s.regs ∧ t.flags = s.flags := by
  have fall : s.rip + addr 2 = e.base + addr 222 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (78) = e.base + addr 300 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (78)) = true := by
    rw [jump]
    exact ((loaded ha h M).2 ⟨300,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if taken then e.base+addr 300 else e.base+addr 222} := by
    rw [ht,i220,step_jcc .e _ h.live (fun _ => canon)]
    simp only [flag,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨?_,h.sp,h.live,h.memory,?_,h.df⟩,rfl,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp


theorem i222Write (pr : Preset) {mem : Mem}
    (h : At e s i mem) (hb : b = step (i222 pr) s) :
    At e b (i+7) mem ∧
    b.regs.get .rax = (s.regs.get .rax) * addr (stride pr) ∧
    ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 7 = e.base + addr (i+7) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  cases pr <;> (
  simp [X86.step,i222,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    imulrEncodable,mulExact,stride,show (Size.q != Size.b) = true from rfl,trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  first | apply And.intro rfl | skip
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem i229Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i229 s) :
    At e b (i+3) mem ∧
    b.regs.get .rax = (s.regs.get .rax) + (s.regs.get .r8) ∧
    ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 3 = e.base + addr (i+3) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i229,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem jump232 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    {mem : Mem} (ha : admitted e m a) (h : At e s 232 mem) (M : Guard e.cpu.mem.read a mem.read) (ht : t = step i232 s) :
    At e t 199 mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (-35) = e.base + addr 199 := by
    rw [h.pc,BitVec.add_assoc,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (-35)) = true := by
    rw [jump]
    exact ((loaded ha h M).2 ⟨199,by rw [bodySize]; decide⟩).1
  have live : Live s := h.live
  rw [ht,i232,step_jmp_rel (-35) live canon]
  refine ⟨⟨jump,h.sp,h.live,h.memory,?_,h.df⟩,rfl⟩
  rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
  exact h.fp



theorem i234Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i234 s) :
    At e b (i+3) mem ∧
    b.regs.get .rax = (s.regs.get .rax) - (s.regs.get .r8) ∧
    ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 3 = e.base + addr (i+3) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i234,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i237Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i237 s) :
    At e b (i+3) mem ∧
    b.flags = Flags.sub .q (s.regs.get .rax) (s.mem.readSize .q (s.regs.get .rsi)) s.flags ∧
    b.regs = s.regs := by
  have pc : s.rip + addr 3 = e.base + addr (i+3) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i237,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  first | exact ⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩ | exact ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,rfl⟩ | exact ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,rfl,rfl⟩

theorem jump240 {s t : Cpu}
    {mem : Mem} (ha : admitted e m a) (h : At e s 240 mem) (M : Guard e.cpu.mem.read a mem.read) (ht : t = step i240 s)
    (taken : Bool) (flag : Cc.eval .ne s.flags = taken) :
    At e t (if taken then 270 else 242) mem ∧ t.regs = s.regs ∧ t.flags = s.flags := by
  have fall : s.rip + addr 2 = e.base + addr 242 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (28) = e.base + addr 270 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (28)) = true := by
    rw [jump]
    exact ((loaded ha h M).2 ⟨270,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if taken then e.base+addr 270 else e.base+addr 242} := by
    rw [ht,i240,step_jcc .ne _ h.live (fun _ => canon)]
    simp only [flag,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨?_,h.sp,h.live,h.memory,?_,h.df⟩,rfl,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp


theorem i242Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i242 s) :
    At e b (i+4) mem ∧
    b.regs.get .rax = (s.mem.readSize .q (s.regs.get .rsi + 8)) ∧
    ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 4 = e.base + addr (i+4) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i242,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i246Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i246 s) :
    At e b (i+4) mem ∧
    b.flags = Flags.sub .q (s.regs.get .rax) (2 : Val) s.flags ∧
    b.regs = s.regs := by
  have pc : s.rip + addr 4 = e.base + addr (i+4) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i246,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  first | exact ⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩ | exact ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,rfl⟩ | exact ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,rfl,rfl⟩

theorem jump250 {s t : Cpu}
    {mem : Mem} (ha : admitted e m a) (h : At e s 250 mem) (M : Guard e.cpu.mem.read a mem.read) (ht : t = step i250 s)
    (taken : Bool) (flag : Cc.eval .ae s.flags = taken) :
    At e t (if taken then 257 else 252) mem ∧ t.regs = s.regs ∧ t.flags = s.flags := by
  have fall : s.rip + addr 2 = e.base + addr 252 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (5) = e.base + addr 257 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (5)) = true := by
    rw [jump]
    exact ((loaded ha h M).2 ⟨257,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if taken then e.base+addr 257 else e.base+addr 252} := by
    rw [ht,i250,step_jcc .ae _ h.live (fun _ => canon)]
    simp only [flag,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨?_,h.sp,h.live,h.memory,?_,h.df⟩,rfl,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp


theorem i252Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i252 s) :
    At e b (i+3) mem ∧
    b.flags = Flags.sub .q (s.regs.get .rax) (s.regs.get .rdi) s.flags ∧
    b.regs = s.regs := by
  have pc : s.rip + addr 3 = e.base + addr (i+3) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i252,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  first | exact ⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩ | exact ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,rfl⟩ | exact ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,rfl,rfl⟩

theorem jump255 {s t : Cpu}
    {mem : Mem} (ha : admitted e m a) (h : At e s 255 mem) (M : Guard e.cpu.mem.read a mem.read) (ht : t = step i255 s)
    (taken : Bool) (flag : Cc.eval .ne s.flags = taken) :
    At e t (if taken then 270 else 257) mem ∧ t.regs = s.regs ∧ t.flags = s.flags := by
  have fall : s.rip + addr 2 = e.base + addr 257 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (13) = e.base + addr 270 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (13)) = true := by
    rw [jump]
    exact ((loaded ha h M).2 ⟨270,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if taken then e.base+addr 270 else e.base+addr 257} := by
    rw [ht,i255,step_jcc .ne _ h.live (fun _ => canon)]
    simp only [flag,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨?_,h.sp,h.live,h.memory,?_,h.df⟩,rfl,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp


theorem i257Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i257 s) :
    At e b (i+4) mem ∧
    b.regs.get .rax = (s.mem.readSize .q (s.regs.get .rcx + 16)) ∧
    ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 4 = e.base + addr (i+4) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i257,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i261Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i261 s) :
    At e b (i+3) mem ∧
    b.regs.get .r11 = (s.regs.get .r11) + (s.regs.get .rax) ∧
    b.flags = Flags.add .q (s.regs.get .r11) (s.regs.get .rax) s.flags ∧
    ∀ g, g ≠ .r11 → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 3 = e.base + addr (i+3) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i261,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem jump264 {s t : Cpu}
    {mem : Mem} (ha : admitted e m a) (h : At e s 264 mem) (M : Guard e.cpu.mem.read a mem.read) (ht : t = step i264 s)
    (taken : Bool) (flag : Cc.eval .ae s.flags = taken) :
    At e t (if taken then 270 else 266) mem ∧ t.regs = s.regs ∧ t.flags = s.flags := by
  have fall : s.rip + addr 2 = e.base + addr 266 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (4) = e.base + addr 270 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (4)) = true := by
    rw [jump]
    exact ((loaded ha h M).2 ⟨270,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if taken then e.base+addr 270 else e.base+addr 266} := by
    rw [ht,i264,step_jcc .ae _ h.live (fun _ => canon)]
    simp only [flag,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨?_,h.sp,h.live,h.memory,?_,h.df⟩,rfl,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp


theorem i266Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i266 s) :
    At e b (i+4) mem ∧
    b.regs.get .r10 = (s.regs.get .r10) ||| (1 : Val) ∧
    ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 4 = e.base + addr (i+4) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i266,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i270Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i270 s) :
    At e b (i+4) mem ∧
    b.regs.get .rcx = (s.regs.get .rcx) + (32 : Val) ∧
    ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 4 = e.base + addr (i+4) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i270,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i274Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i274 s) :
    At e b (i+4) mem ∧
    b.regs.get .r10 = (s.regs.get .r10) - (2 : Val) ∧
    ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 4 = e.base + addr (i+4) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i274,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem jump278 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    {mem : Mem} (ha : admitted e m a) (h : At e s 278 mem) (M : Guard e.cpu.mem.read a mem.read) (ht : t = step i278 s) :
    At e t 46 mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 5 + (-237) = e.base + addr 46 := by
    rw [h.pc,BitVec.add_assoc,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 5 + (-237)) = true := by
    rw [jump]
    exact ((loaded ha h M).2 ⟨46,by rw [bodySize]; decide⟩).1
  have live : Live s := h.live
  rw [ht,i278,step_jmp_rel (-237) live canon]
  refine ⟨⟨jump,h.sp,h.live,h.memory,?_,h.df⟩,rfl⟩
  rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
  exact h.fp



theorem i283Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i283 s) :
    At e b (i+3) mem ∧
    b.flags = Flags.logic .q (s.regs.get .r10) s.undefBit.1 s.flags ∧
    b.regs = s.regs := by
  have pc : s.rip + addr 3 = e.base + addr (i+3) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i283,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  first | exact ⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩ | exact ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,rfl⟩ | exact ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,rfl,rfl⟩

theorem jump286 {s t : Cpu}
    {mem : Mem} (ha : admitted e m a) (h : At e s 286 mem) (M : Guard e.cpu.mem.read a mem.read) (ht : t = step i286 s)
    (taken : Bool) (flag : Cc.eval .ne s.flags = taken) :
    At e t (if taken then 294 else 288) mem ∧ t.regs = s.regs ∧ t.flags = s.flags := by
  have fall : s.rip + addr 2 = e.base + addr 288 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (6) = e.base + addr 294 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (6)) = true := by
    rw [jump]
    exact ((loaded ha h M).2 ⟨294,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if taken then e.base+addr 294 else e.base+addr 288} := by
    rw [ht,i286,step_jcc .ne _ h.live (fun _ => canon)]
    simp only [flag,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨?_,h.sp,h.live,h.memory,?_,h.df⟩,rfl,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp


theorem i288Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i288 s) :
    At e b (i+3) (s.mem.writeSize .q (s.regs.get .rdx) (s.regs.get .r11)) ∧
    b.regs = s.regs := by
  have pc : s.rip + addr 3 = e.base + addr (i+3) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i288,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  first | exact ⟨pc,h.sp,h.live,rfl,h.fp,h.df⟩ | exact ⟨⟨pc,h.sp,h.live,rfl,h.fp,h.df⟩,rfl⟩

theorem i291Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i291 s) :
    At e b (i+2) mem ∧
    b.regs.get .rax = 0 ∧
    ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 2 = e.base + addr (i+2) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i291,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_,?_⟩
  · simp [Cpu.setReg,Value.writeView,Cpu.getReg,Value.trunc,Regs.get_set_same] <;> try rfl
  · intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i294Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i294 s) :
    At e b (i+5) mem ∧
    b.regs.get .rax = (4 : Val) ∧
    ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 5 = e.base + addr (i+5) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i294,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_,?_⟩
  · simp [Cpu.setReg,Value.writeView,Cpu.getReg,Value.trunc,Regs.get_set_same] <;> try rfl
  · intro g hg; cases g <;> first | rfl | exact (hg rfl).elim
theorem i300Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i300 s) :
    At e b (i+5) mem ∧
    b.regs.get .rax = (33 : Val) ∧
    ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 5 = e.base + addr (i+5) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i300,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_,?_⟩
  · simp [Cpu.setReg,Value.writeView,Cpu.getReg,Value.trunc,Regs.get_set_same] <;> try rfl
  · intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

end Lantern.X86_64.AttestationScore

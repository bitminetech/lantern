import LanternProofs.X86_64.BeaconStateCopy.Repeat
namespace Lantern.X86_64.BeaconStateCopy

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.BeaconStateCopy
open Lantern.Reference.StateCopySize (Cursor Scan Part tableBytes cap addrPlus addrMinus addrMul addrNat leftShift rightShift notZero)
open Lantern.Reference.StateCopySize (byteIn)
open Lantern.Reference.StateCopySize (rounded limitTest sumOver allottedLt spaceEq spaceLt)
open Lantern.Proofs.BeaconStateCopy Lantern.Contract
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

variable {j v p : Nat} {t : Cpu}
theorem Ready.store (h : Ready e a i s) (g : Grant a true p 8) (lt : v < 2^64)
    (step : At e t j (s.mem.writeSize .q (addr p) (addr v))) :
    Ready e a j t ∧ ForkDataRoot.Wrote s.mem.read t.mem.read p 8 v := by
  have out := writeSize_q_unchanged s.mem p (addr v) g.fits
  rw [← step.memory] at out
  refine ⟨⟨by rw [step.memory];exact step,⟨?_⟩⟩,?_,out⟩
  · intro q hw
    exact (out q (fun hq => hw (g.inside q hq))).trans (h.guard.outside q hw)
  · rw [step.memory];exact (readLE_write8 _ _ _ g.fits).trans (addrNat lt)

theorem i522Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i522 s) :
    At e b (i+3) mem ∧
    b.regs.get .r11 = (s.regs.get .rsi) ∧
    ∀ g, g ≠ .r11 → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 3 = e.base + addr (i+3) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i522,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i535Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i535 s) :
    At e b (i+3) mem ∧
    b.regs.get .rdi = (s.regs.get .rdx) ∧
    ∀ g, g ≠ .rdi → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 3 = e.base + addr (i+3) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i535,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i551Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i551 s) :
    At e b (i+3) mem ∧
    b.regs.get .rcx = (s.regs.get .rax) ∧
    ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 3 = e.base + addr (i+3) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i551,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i629Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i629 s) :
    At e b (i+3) mem ∧
    b.regs.get .rax = (s.regs.get .rax) - (s.regs.get .r8) ∧
    b.flags = Flags.sub .q (s.regs.get .rax) (s.regs.get .r8) s.flags ∧
    ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 3 = e.base + addr (i+3) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i629,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i639Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i639 s) :
    At e b (i+3) mem ∧
    b.regs.get .rax = (s.mem.readSize .q (s.regs.get .rcx)) ∧
    ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 3 = e.base + addr (i+3) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i639,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i651Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i651 s) :
    At e b (i+3) mem ∧
    b.regs.get .r10 = (s.regs.get .rdi) ∧
    ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 3 = e.base + addr (i+3) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i651,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i664Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i664 s) :
    At e b (i+3) mem ∧
    b.regs.get .rdi = (s.regs.get .rdx) ∧
    ∀ g, g ≠ .rdi → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 3 = e.base + addr (i+3) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i664,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i678Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i678 s) :
    At e b (i+3) mem ∧
    b.regs.get .rcx = (s.regs.get .rax) ∧
    ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 3 = e.base + addr (i+3) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i678,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem jump761 {s t : Cpu}
    {mem : Mem} (ha : admitted e m a) (h : At e s 261 mem) (M : Guard e.cpu.mem.read a mem.read) (ht : t = step i761 s)
    (taken : Bool) (flag : Cc.eval .b s.flags = taken) :
    At e t (if taken then 266 else 263) mem ∧ t.regs = s.regs ∧ t.flags = s.flags := by
  have fall : s.rip + addr 2 = e.base + addr 263 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (3) = e.base + addr 266 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (3)) = true := by
    rw [jump]
    exact ((loaded ha h M).2 ⟨266,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if taken then e.base+addr 266 else e.base+addr 263} := by
    rw [ht,i761,step_jcc .b _ h.live (fun _ => canon)]
    simp only [flag,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨?_,h.sp,h.live,h.memory,?_,h.df⟩,rfl,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp


end Lantern.X86_64.BeaconStateCopy

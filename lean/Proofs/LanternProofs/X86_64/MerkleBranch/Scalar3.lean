import LanternProofs.X86_64.MerkleBranch.Program

namespace Lantern.X86_64.MerkleBranch

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.MerkleBranch
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.X86_64.lantern_sha256_at (shaOffset shaAddress callDisp linkedBytes)
open Lantern.Proofs.X86_64.CryptoCall (fetchWithSha)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}

theorem exec172 (live : s.ms = none) (ht : t = step i172 s) :
    t.rip = s.rip + addr 8 ∧ t.ms = none ∧ Crypto.X86_64.platformState t = Crypto.X86_64.platformState s ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem ∧ t.regs.get .r15 = s.regs.get .rsp + 128 ∧
      ∀ g, g ≠ .r15 → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  rw [ht]
  simp [X86.step,i172,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult,Flags.logic,Flags.fromResult,Value.isZero]
  repeat' apply And.intro
  all_goals first | exact live | rfl | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem exec180 (live : s.ms = none) (ht : t = step i180 s) :
    t.rip = s.rip + addr 4 ∧ t.ms = none ∧ Crypto.X86_64.platformState t = Crypto.X86_64.platformState s ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem ∧ t.regs.get .rbx = s.regs.get .rbx + 32 ∧
      ∀ g, g ≠ .rbx → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  rw [ht]
  simp [X86.step,i180,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult,Flags.logic,Flags.fromResult,Value.isZero]
  repeat' apply And.intro
  all_goals first | exact live | rfl | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem exec184 (live : s.ms = none) (ht : t = step i184 s) :
    t.rip = s.rip + addr 3 ∧ t.ms = none ∧ Crypto.X86_64.platformState t = Crypto.X86_64.platformState s ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem ∧ t.regs.get .r12 = s.regs.get .r12 >>> 1 ∧
      ∀ g, g ≠ .r12 → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  rw [ht]
  simp [X86.step,i184,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult,Flags.logic,Flags.fromResult,Value.isZero]
  repeat' apply And.intro
  all_goals first | exact live | rfl | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem exec187 (live : s.ms = none) (ht : t = step i187 s) :
    t.rip = s.rip + addr 3 ∧ t.ms = none ∧ Crypto.X86_64.platformState t = Crypto.X86_64.platformState s ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem ∧ t.regs.get .rbp = s.regs.get .rbp - 1 ∧
      ∀ g, g ≠ .rbp → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  rw [ht]
  simp [X86.step,i187,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult,Flags.logic,Flags.fromResult,Value.isZero]
  repeat' apply And.intro
  all_goals first | exact live | rfl | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem exec195 (live : s.ms = none) (ht : t = step i195 s) :
    t.rip = s.rip + addr 2 ∧ t.ms = none ∧ Crypto.X86_64.platformState t = Crypto.X86_64.platformState s ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem ∧ t.regs.get .rax = 0 ∧
      ∀ g, g ≠ .rax → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  rw [ht]
  simp [X86.step,i195,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult,Flags.logic,Flags.fromResult,Value.isZero]
  repeat' apply And.intro
  all_goals first | exact live | rfl | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem exec197 (live : s.ms = none) (ht : t = step i197 s) :
    t.rip = s.rip + addr 3 ∧ t.ms = none ∧ Crypto.X86_64.platformState t = Crypto.X86_64.platformState s ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem ∧ t.regs.get .rdx = s.mem.readSize .q (s.regs.get .r15) ∧
      ∀ g, g ≠ .rdx → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  rw [ht]
  simp [X86.step,i197,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult,Flags.logic,Flags.fromResult,Value.isZero]
  repeat' apply And.intro
  all_goals first | exact live | rfl | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem exec200 (live : s.ms = none) (ht : t = step i200 s) :
    t.rip = s.rip + addr 4 ∧ t.ms = none ∧ Crypto.X86_64.platformState t = Crypto.X86_64.platformState s ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem ∧ t.regs.get .rcx = s.mem.readSize .q (s.regs.get .r13) ∧
      ∀ g, g ≠ .rcx → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  rw [ht]
  simp [X86.step,i200,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult,Flags.logic,Flags.fromResult,Value.isZero]
  repeat' apply And.intro
  all_goals first | exact live | rfl | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem exec204 (live : s.ms = none) (ht : t = step i204 s) :
    t.rip = s.rip + addr 3 ∧ t.ms = none ∧ Crypto.X86_64.platformState t = Crypto.X86_64.platformState s ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem ∧ t.regs.get .rdx = s.regs.get .rdx ^^^ s.regs.get .rcx ∧
      ∀ g, g ≠ .rdx → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  rw [ht]
  simp [X86.step,i204,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult,Flags.logic,Flags.fromResult,Value.isZero]
  repeat' apply And.intro
  all_goals first | exact live | rfl | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem exec207 (live : s.ms = none) (ht : t = step i207 s) :
    t.rip = s.rip + addr 3 ∧ t.ms = none ∧ Crypto.X86_64.platformState t = Crypto.X86_64.platformState s ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem ∧ t.regs.get .rax = s.regs.get .rax ||| s.regs.get .rdx ∧
      ∀ g, g ≠ .rax → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  rw [ht]
  simp [X86.step,i207,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult,Flags.logic,Flags.fromResult,Value.isZero]
  repeat' apply And.intro
  all_goals first | exact live | rfl | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem exec210 (live : s.ms = none) (ht : t = step i210 s) :
    t.rip = s.rip + addr 4 ∧ t.ms = none ∧ Crypto.X86_64.platformState t = Crypto.X86_64.platformState s ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem ∧ t.regs.get .rdx = s.mem.readSize .q (s.regs.get .r15 + 8) ∧
      ∀ g, g ≠ .rdx → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  rw [ht]
  simp [X86.step,i210,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult,Flags.logic,Flags.fromResult,Value.isZero]
  repeat' apply And.intro
  all_goals first | exact live | rfl | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem exec214 (live : s.ms = none) (ht : t = step i214 s) :
    t.rip = s.rip + addr 4 ∧ t.ms = none ∧ Crypto.X86_64.platformState t = Crypto.X86_64.platformState s ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem ∧ t.regs.get .rcx = s.mem.readSize .q (s.regs.get .r13 + 8) ∧
      ∀ g, g ≠ .rcx → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  rw [ht]
  simp [X86.step,i214,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult,Flags.logic,Flags.fromResult,Value.isZero]
  repeat' apply And.intro
  all_goals first | exact live | rfl | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

end Lantern.X86_64.MerkleBranch

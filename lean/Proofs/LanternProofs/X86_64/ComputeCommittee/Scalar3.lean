import LanternProofs.X86_64.ComputeCommittee.Program

namespace Lantern.X86_64.ComputeCommittee

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.ComputeCommittee
open Lantern.Reference.ShuffledIndex (rounds roundBound prefixIndex prefixBound seedAt Seed inside rootExt)
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.X86_64.lantern_sha256_at (shaOffset shaAddress)
open Lantern.Proofs.X86_64.lantern_sha256_short (linkedBytes)
open Lantern.Proofs.X86_64.CryptoCall (fetchWithSha)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


theorem exec78 (live : s.ms = none) (ht : t = step i78 s) :
    t.rip = s.rip + addr 3 ∧ t.ms = none ∧ Crypto.X86_64.platformState t = Crypto.X86_64.platformState s ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem ∧ t.regs.get .r13 = s.regs.get .rax ∧
      ∀ g, g ≠ .r13 → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  rw [ht]
  simp [X86.step,i78,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,Flags.logic,Flags.fromResult,Value.isZero,Cc.eval]
  repeat' apply And.intro
  all_goals first | exact live | rfl | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem exec81 (live : s.ms = none) (ht : t = step i81 s) :
    t.rip = s.rip + addr 3 ∧ t.ms = none ∧ Crypto.X86_64.platformState t = Crypto.X86_64.platformState s ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem ∧ t.regs.get .rax = s.regs.get .rsi ∧
      ∀ g, g ≠ .rax → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  rw [ht]
  simp [X86.step,i81,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,Flags.logic,Flags.fromResult,Value.isZero,Cc.eval]
  repeat' apply And.intro
  all_goals first | exact live | rfl | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem exec84 (live : s.ms = none) (ht : t = step i84 s) :
    t.rip = s.rip + addr 3 ∧ t.ms = none ∧ Crypto.X86_64.platformState t = Crypto.X86_64.platformState s ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem ∧ t.regs.get .rax = s.regs.get .rax - s.regs.get .r8 ∧
      ∀ g, g ≠ .rax → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  rw [ht]
  simp [X86.step,i84,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,Flags.logic,Flags.fromResult,Value.isZero,Cc.eval]
  repeat' apply And.intro
  all_goals first | exact live | rfl | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem exec87 (live : s.ms = none) (ht : t = step i87 s) :
    t.rip = s.rip + addr 2 ∧ t.ms = none ∧ Crypto.X86_64.platformState t = Crypto.X86_64.platformState s ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem ∧ t.regs.get .rdx = 0 ∧
      ∀ g, g ≠ .rdx → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  rw [ht]
  simp [X86.step,i87,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,Flags.logic,Flags.fromResult,Value.isZero,Cc.eval]
  repeat' apply And.intro
  all_goals first | exact live | rfl | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem exec92 (live : s.ms = none) (ht : t = step i92 s) :
    t.rip = s.rip + addr 3 ∧ t.ms = none ∧ Crypto.X86_64.platformState t = Crypto.X86_64.platformState s ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem ∧ t.regs.get .r12 = s.regs.get .rax ∧
      ∀ g, g ≠ .r12 → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  rw [ht]
  simp [X86.step,i92,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,Flags.logic,Flags.fromResult,Value.isZero,Cc.eval]
  repeat' apply And.intro
  all_goals first | exact live | rfl | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem exec95 (live : s.ms = none) (ht : t = step i95 s) :
    t.rip = s.rip + addr 3 ∧ t.ms = none ∧ Crypto.X86_64.platformState t = Crypto.X86_64.platformState s ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem ∧ t.flags.cf = decide ((s.regs.get .r12).toNat < (s.regs.get .r13).toNat) ∧ t.flags.zf = (s.regs.get .r12 - s.regs.get .r13 == 0) ∧ t.regs = s.regs := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  rw [ht]
  simp [X86.step,i95,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,Flags.logic,Flags.fromResult,Value.isZero,Cc.eval]
  repeat' apply And.intro
  all_goals first | exact live | rfl

end Lantern.X86_64.ComputeCommittee

import LanternProofs.X86_64.ShuffledPermutation.Program

namespace Lantern.X86_64.ShuffledPermutation

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.ShuffledPermutation
open Lantern.Reference.ShuffledIndex (rounds roundBound prefixIndex prefixBound seedAt Seed inside rootExt)
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.X86_64.lantern_sha256_at (shaOffset shaAddress)
open Lantern.Proofs.X86_64.lantern_sha256_short (linkedBytes)
open Lantern.Proofs.X86_64.CryptoCall (fetchWithSha)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


theorem exec262 (live : s.ms = none) (ht : t = step i262 s) :
    t.rip = s.rip + addr 3 ∧ t.ms = none ∧ Crypto.X86_64.platformState t = Crypto.X86_64.platformState s ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem ∧ t.regs.get .rcx = s.regs.get .rcx ||| s.regs.get .r14 ∧
      ∀ g, g ≠ .rcx → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  rw [ht]
  cases hz : s.flags.zf
  all_goals simp [X86.step,i262,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,Flags.logic,Flags.fromResult,Value.isZero,Cc.eval,Cc.eval,hz]
  all_goals repeat' apply And.intro
  all_goals first | exact live | rfl | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem exec265 (live : s.ms = none) (ht : t = step i265 s) :
    t.rip = s.rip + addr 5 ∧ t.ms = none ∧ Crypto.X86_64.platformState t = Crypto.X86_64.platformState s ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem.writeSize .q (s.regs.get .rsp + 64) (s.regs.get .rcx) ∧ t.regs = s.regs := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  rw [ht]
  simp [X86.step,i265,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,Flags.logic,Flags.fromResult,Value.isZero,Cc.eval]
  repeat' apply And.intro
  all_goals first | exact live | rfl

theorem exec270 (live : s.ms = none) (ht : t = step i270 s) :
    t.rip = s.rip + addr 5 ∧ t.ms = none ∧ Crypto.X86_64.platformState t = Crypto.X86_64.platformState s ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem ∧ t.regs.get .rdi = s.regs.get .rsp + 32 ∧
      ∀ g, g ≠ .rdi → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  rw [ht]
  simp [X86.step,i270,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,Flags.logic,Flags.fromResult,Value.isZero,Cc.eval]
  repeat' apply And.intro
  all_goals first | exact live | rfl | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem exec275 (live : s.ms = none) (ht : t = step i275 s) :
    t.rip = s.rip + addr 9 ∧ t.ms = none ∧ Crypto.X86_64.platformState t = Crypto.X86_64.platformState s ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem.writeSize .q (s.regs.get .rsp + 104) 37 ∧ t.regs = s.regs := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  rw [ht]
  simp [X86.step,i275,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,Flags.logic,Flags.fromResult,Value.isZero,Cc.eval]
  repeat' apply And.intro
  all_goals first | exact live | rfl

theorem exec284 (live : s.ms = none) (ht : t = step i284 s) :
    t.rip = s.rip + addr 5 ∧ t.ms = none ∧ Crypto.X86_64.platformState t = Crypto.X86_64.platformState s ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem ∧ t.regs.get .rsi = s.regs.get .rsp + 104 ∧
      ∀ g, g ≠ .rsi → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  rw [ht]
  simp [X86.step,i284,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,Flags.logic,Flags.fromResult,Value.isZero,Cc.eval]
  repeat' apply And.intro
  all_goals first | exact live | rfl | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem exec289 (live : s.ms = none) (ht : t = step i289 s) :
    t.rip = s.rip + addr 4 ∧ t.ms = none ∧ Crypto.X86_64.platformState t = Crypto.X86_64.platformState s ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem ∧ t.regs.get .rax = s.regs.get .rax <<< 5 ∧
      ∀ g, g ≠ .rax → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  rw [ht]
  simp [X86.step,i289,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,Flags.logic,Flags.fromResult,Value.isZero,Cc.eval,show Flags.shiftCount .q 5#8 = 5 from rfl]
  repeat' apply And.intro
  all_goals first | exact live | rfl | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem exec293 (live : s.ms = none) (ht : t = step i293 s) :
    t.rip = s.rip + addr 4 ∧ t.ms = none ∧ Crypto.X86_64.platformState t = Crypto.X86_64.platformState s ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem ∧ t.regs.get .rdx = s.regs.get .r12 + s.regs.get .rax ∧
      ∀ g, g ≠ .rdx → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  rw [ht]
  simp [X86.step,i293,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,Flags.logic,Flags.fromResult,Value.isZero,Cc.eval,show Scale.s1.toVal = 1#64 from rfl]
  repeat' apply And.intro
  all_goals first | exact live | rfl | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

end Lantern.X86_64.ShuffledPermutation

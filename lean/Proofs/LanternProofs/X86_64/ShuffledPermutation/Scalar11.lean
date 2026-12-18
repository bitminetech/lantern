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


theorem exec359 (live : s.ms = none) (ht : t = step i359 s) :
    t.rip = s.rip + addr 3 ∧ t.ms = none ∧ Crypto.X86_64.platformState t = Crypto.X86_64.platformState s ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem ∧ t.regs.get .rcx = s.regs.get .rcx &&& 7 ∧
      ∀ g, g ≠ .rcx → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  rw [ht]
  simp [X86.step,i359,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,Flags.logic,Flags.fromResult,Value.isZero,Cc.eval]
  repeat' apply And.intro
  all_goals try first | exact live | rfl | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)
  simp [Cpu.setReg, Cpu.getReg, Cpu.setFlags, Cpu.undefBit, Regs.get, Regs.set, Value.writeView, Value.trunc, Value.zext, Flags.shiftCount, Size.bits, Mem.readSize,Mem.readN,Size.mask,BitVec.and_assoc]

theorem exec362 (live : s.ms = none) (ht : t = step i362 s) :
    t.rip = s.rip + addr 2 ∧ t.ms = none ∧ Crypto.X86_64.platformState t = Crypto.X86_64.platformState s ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem ∧ t.regs.get .rax = ((s.regs.get .rax &&& Size.d.mask &&& Size.d.mask) >>> (Flags.shiftCount .d ((s.getReg .b .rcx).setWidth 8))) &&& Size.d.mask ∧
      ∀ g, g ≠ .rax → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  rw [ht]
  simp [X86.step,i362,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,Flags.logic,Flags.fromResult,Value.isZero,Cc.eval]
  split <;> repeat' apply And.intro
  all_goals first | exact live | rfl | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem exec364 (live : s.ms = none) (ht : t = step i364 s) :
    t.rip = s.rip + addr 2 ∧ t.ms = none ∧ Crypto.X86_64.platformState t = Crypto.X86_64.platformState s ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem ∧ t.flags.zf = ((s.regs.get .rax &&& 1) == 0) ∧ t.regs = s.regs := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  rw [ht]
  simp [X86.step,i364,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,Flags.logic,Flags.fromResult,Value.isZero,Cc.eval]
  repeat' apply And.intro
  all_goals try first | exact live | rfl
  simp [Cpu.setReg, Cpu.getReg, Cpu.setFlags, Cpu.undefBit, Regs.get, Regs.set, Value.writeView, Value.trunc, Value.zext, Flags.shiftCount, Size.bits, Mem.readSize,Mem.readN,Size.mask,BitVec.and_assoc]

theorem exec366 (live : s.ms = none) (ht : t = step i366 s) :
    t.rip = s.rip + addr 4 ∧ t.ms = none ∧ Crypto.X86_64.platformState t = Crypto.X86_64.platformState s ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem ∧ t.regs.get .rsi = (if !s.flags.zf then s.regs.get .rdi else s.regs.get .rsi) ∧
      ∀ g, g ≠ .rsi → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  rw [ht]
  simp [X86.step,i366,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,Flags.logic,Flags.fromResult,Value.isZero,Cc.eval]
  repeat' apply And.intro
  all_goals first | exact live | rfl | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem exec370 (live : s.ms = none) (ht : t = step i370 s) :
    t.rip = s.rip + addr 5 ∧ t.ms = none ∧ Crypto.X86_64.platformState t = Crypto.X86_64.platformState s ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem.writeSize .q (s.regs.get .r13 + s.regs.get .r8 * 8) (s.regs.get .rsi) ∧ t.regs = s.regs := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  rw [ht]
  simp [X86.step,i370,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,Flags.logic,Flags.fromResult,Value.isZero,Cc.eval,show Scale.s8.toVal = 8#64 from rfl]
  repeat' apply And.intro
  all_goals first | exact live | rfl

theorem exec375 (live : s.ms = none) (ht : t = step i375 s) :
    t.rip = s.rip + addr 3 ∧ t.ms = none ∧ Crypto.X86_64.platformState t = Crypto.X86_64.platformState s ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem ∧ t.regs.get .r8 = s.regs.get .r8 + 1 ∧
      ∀ g, g ≠ .r8 → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  rw [ht]
  simp [X86.step,i375,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,Flags.logic,Flags.fromResult,Value.isZero,Cc.eval]
  repeat' apply And.intro
  all_goals first | exact live | rfl | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem exec378 (live : s.ms = none) (ht : t = step i378 s) :
    t.rip = s.rip + addr 3 ∧ t.ms = none ∧ Crypto.X86_64.platformState t = Crypto.X86_64.platformState s ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem ∧ t.flags.cf = decide ((s.regs.get .r8).toNat < (s.regs.get .rbx).toNat) ∧ t.regs = s.regs := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  rw [ht]
  simp [X86.step,i378,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,Flags.logic,Flags.fromResult,Value.isZero,Cc.eval]
  repeat' apply And.intro
  all_goals first | exact live | rfl

end Lantern.X86_64.ShuffledPermutation

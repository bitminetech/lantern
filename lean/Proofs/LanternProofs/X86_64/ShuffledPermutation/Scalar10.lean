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


theorem exec330 (live : s.ms = none) (ht : t = step i330 s) :
    t.rip = s.rip + addr 3 ∧ t.ms = none ∧ Crypto.X86_64.platformState t = Crypto.X86_64.platformState s ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem ∧ t.flags.cf = decide ((s.regs.get .rdi).toNat < (s.regs.get .rbx).toNat) ∧ t.regs = s.regs := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  rw [ht]
  simp [X86.step,i330,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,Flags.logic,Flags.fromResult,Value.isZero,Cc.eval]
  repeat' apply And.intro
  all_goals first | exact live | rfl

theorem exec333 (live : s.ms = none) (ht : t = step i333 s) :
    t.rip = s.rip + addr 4 ∧ t.ms = none ∧ Crypto.X86_64.platformState t = Crypto.X86_64.platformState s ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem ∧ t.regs.get .rdi = (if !s.flags.cf then s.regs.get .rax else s.regs.get .rdi) ∧
      ∀ g, g ≠ .rdi → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  rw [ht]
  simp [X86.step,i333,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,Flags.logic,Flags.fromResult,Value.isZero,Cc.eval]
  repeat' apply And.intro
  all_goals first | exact live | rfl | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem exec337 (live : s.ms = none) (ht : t = step i337 s) :
    t.rip = s.rip + addr 3 ∧ t.ms = none ∧ Crypto.X86_64.platformState t = Crypto.X86_64.platformState s ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem ∧ t.regs.get .rax = s.regs.get .rdi ∧
      ∀ g, g ≠ .rax → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  rw [ht]
  simp [X86.step,i337,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,Flags.logic,Flags.fromResult,Value.isZero,Cc.eval]
  repeat' apply And.intro
  all_goals first | exact live | rfl | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem exec340 (live : s.ms = none) (ht : t = step i340 s) :
    t.rip = s.rip + addr 3 ∧ t.ms = none ∧ Crypto.X86_64.platformState t = Crypto.X86_64.platformState s ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem ∧ t.flags.cf = decide ((s.regs.get .rsi).toNat < (s.regs.get .rdi).toNat) ∧ t.flags.zf = (s.regs.get .rsi - s.regs.get .rdi == 0) ∧ t.regs = s.regs := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  rw [ht]
  simp [X86.step,i340,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,Flags.logic,Flags.fromResult,Value.isZero,Cc.eval]
  repeat' apply And.intro
  all_goals first | exact live | rfl

theorem exec343 (live : s.ms = none) (ht : t = step i343 s) :
    t.rip = s.rip + addr 4 ∧ t.ms = none ∧ Crypto.X86_64.platformState t = Crypto.X86_64.platformState s ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem ∧ t.regs.get .rax = (if !s.flags.cf && !s.flags.zf then s.regs.get .rsi else s.regs.get .rax) ∧
      ∀ g, g ≠ .rax → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  rw [ht]
  simp [X86.step,i343,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,Flags.logic,Flags.fromResult,Value.isZero,Cc.eval]
  repeat' apply And.intro
  all_goals first | exact live | rfl | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem exec347 (live : s.ms = none) (ht : t = step i347 s) :
    t.rip = s.rip + addr 3 ∧ t.ms = none ∧ Crypto.X86_64.platformState t = Crypto.X86_64.platformState s ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem ∧ t.regs.get .rcx = s.regs.get .rax ∧
      ∀ g, g ≠ .rcx → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  rw [ht]
  simp [X86.step,i347,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,Flags.logic,Flags.fromResult,Value.isZero,Cc.eval]
  repeat' apply And.intro
  all_goals first | exact live | rfl | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem exec350 (live : s.ms = none) (ht : t = step i350 s) :
    t.rip = s.rip + addr 4 ∧ t.ms = none ∧ Crypto.X86_64.platformState t = Crypto.X86_64.platformState s ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem ∧ t.regs.get .rax = s.regs.get .rax >>> 3 ∧
      ∀ g, g ≠ .rax → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  rw [ht]
  simp [X86.step,i350,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,Flags.logic,Flags.fromResult,Value.isZero,Cc.eval,show Flags.shiftCount .q 3#8 = 3 from rfl]
  repeat' apply And.intro
  all_goals first | exact live | rfl | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem exec354 (live : s.ms = none) (ht : t = step i354 s) :
    t.rip = s.rip + addr 5 ∧ t.ms = none ∧ Crypto.X86_64.platformState t = Crypto.X86_64.platformState s ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem ∧ t.regs.get .rax = (s.mem.read (s.regs.get .r12 + s.regs.get .rax)).zeroExtend 64 ∧
      ∀ g, g ≠ .rax → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  rw [ht]
  simp [X86.step,i354,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,Flags.logic,Flags.fromResult,Value.isZero,Cc.eval,show Scale.s1.toVal = 1#64 from rfl]
  repeat' apply And.intro
  all_goals try first | exact live | rfl | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)
  simp [Cpu.setReg, Cpu.getReg, Cpu.setFlags, Cpu.undefBit, Regs.get, Regs.set, Value.writeView, Value.trunc, Value.zext, Flags.shiftCount, Size.bits, Mem.readSize,Mem.readN,Size.mask,BitVec.and_assoc]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and,BitVec.toNat_setWidth,BitVec.toNat_ofNat]
  rw [show 255%2^64 = 2^8-1 by decide,Nat.and_two_pow_sub_one_eq_mod];omega

end Lantern.X86_64.ShuffledPermutation

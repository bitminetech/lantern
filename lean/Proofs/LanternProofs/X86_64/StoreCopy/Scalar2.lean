import LanternProofs.X86_64.StoreCopy.Frame

namespace Lantern.Proofs.X86_64.StoreCopy

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.StoreCopy
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}



theorem exec83 (live : s.ms = none) (ht : t = step i83 s) :
    t.rip = s.rip + addr 4 ∧ t.ms = none ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem ∧ t.regs.get .rcx = s.regs.get .rcx >>> 5 ∧
      ∀ g, g ≠ .rcx → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  rw [ht]
  simp [X86.step,i83,GetIndexForNewBuilder.log2SlotsPerEpoch,GetIndexForNewBuilder.slotsPerEpoch,GetIndexForNewBuilder.toEthLibPreset,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval]
  repeat' apply And.intro
  all_goals first | exact live | rfl | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem exec87 (live : s.ms = none) (ht : t = step i87 s) :
    t.rip = s.rip + addr 3 ∧ t.ms = none ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem ∧ t.flags.cf = decide ((s.regs.get .rcx).toNat < (s.regs.get .r10 : Val).toNat) ∧ t.flags.zf = (s.regs.get .rcx - (s.regs.get .r10) == 0) ∧ t.regs = s.regs := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  rw [ht]
  simp [X86.step,i87,GetIndexForNewBuilder.log2SlotsPerEpoch,GetIndexForNewBuilder.slotsPerEpoch,GetIndexForNewBuilder.toEthLibPreset,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval]
  repeat' apply And.intro
  all_goals first | exact live | rfl

theorem exec96 (live : s.ms = none) (ht : t = step i96 s) :
    t.rip = s.rip + addr 3 ∧ t.ms = none ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem ∧ t.regs.get .rsi = s.regs.get .r9 ∧
      ∀ g, g ≠ .rsi → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  rw [ht]
  simp [X86.step,i96,GetIndexForNewBuilder.log2SlotsPerEpoch,GetIndexForNewBuilder.slotsPerEpoch,GetIndexForNewBuilder.toEthLibPreset,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval]
  repeat' apply And.intro
  all_goals first | exact live | rfl | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem exec99 (live : s.ms = none) (ht : t = step i99 s) :
    t.rip = s.rip + addr 4 ∧ t.ms = none ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem ∧ t.regs.get .rsi = s.regs.get .rsi + 8 ∧
      ∀ g, g ≠ .rsi → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  rw [ht]
  simp [X86.step,i99,GetIndexForNewBuilder.log2SlotsPerEpoch,GetIndexForNewBuilder.slotsPerEpoch,GetIndexForNewBuilder.toEthLibPreset,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval]
  repeat' apply And.intro
  all_goals first | exact live | rfl | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem exec103 (live : s.ms = none) (ht : t = step i103 s) :
    t.rip = s.rip + addr 3 ∧ t.ms = none ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem ∧ t.regs.get .rdi = s.regs.get .r8 ∧
      ∀ g, g ≠ .rdi → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  rw [ht]
  simp [X86.step,i103,GetIndexForNewBuilder.log2SlotsPerEpoch,GetIndexForNewBuilder.slotsPerEpoch,GetIndexForNewBuilder.toEthLibPreset,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval]
  repeat' apply And.intro
  all_goals first | exact live | rfl | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem exec106 (live : s.ms = none) (ht : t = step i106 s) :
    t.rip = s.rip + addr 4 ∧ t.ms = none ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem ∧ t.regs.get .rdi = s.regs.get .rdi + 8 ∧
      ∀ g, g ≠ .rdi → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  rw [ht]
  simp [X86.step,i106,GetIndexForNewBuilder.log2SlotsPerEpoch,GetIndexForNewBuilder.slotsPerEpoch,GetIndexForNewBuilder.toEthLibPreset,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval]
  repeat' apply And.intro
  all_goals first | exact live | rfl | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem exec110 (live : s.ms = none) (ht : t = step i110 s) :
    t.rip = s.rip + addr 5 ∧ t.ms = none ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem ∧ t.regs.get .rcx = 2216 ∧
      ∀ g, g ≠ .rcx → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  rw [ht]
  simp [X86.step,i110,GetIndexForNewBuilder.log2SlotsPerEpoch,GetIndexForNewBuilder.slotsPerEpoch,GetIndexForNewBuilder.toEthLibPreset,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval]
  repeat' apply And.intro
  all_goals first | exact live | rfl | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

end Lantern.Proofs.X86_64.StoreCopy

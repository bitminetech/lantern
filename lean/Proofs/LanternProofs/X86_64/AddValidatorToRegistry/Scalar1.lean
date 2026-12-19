import LanternProofs.AddValidatorToRegistry.Finish
import LanternProofs.X86_64.AddValidatorToRegistry.Basic

namespace Lantern.Proofs.X86_64.AddValidatorToRegistry

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.AddValidatorToRegistry
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4800000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


theorem exec37 (live : s.ms = none) (ht : t = step i37 s) :
    t.rip = s.rip + addr 4 ∧ t.ms = none ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem ∧ t.regs.get .rax = (s.regs.get .rax) >>> 7 ∧
      ∀ g, g ≠ .rax → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  all_goals simp [X86.step,i37,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval]
  all_goals repeat' apply And.intro
  all_goals first | exact live | rfl | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem exec41 (live : s.ms = none) (ht : t = step i41 s) :
    t.rip = s.rip + addr 3 ∧ t.ms = none ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem ∧ t.flags.cf = decide ((s.regs.get .r8).toNat < (s.regs.get .rax).toNat) ∧ t.regs = s.regs := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  all_goals simp [X86.step,i41,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval]
  all_goals repeat' apply And.intro
  all_goals first | exact live | rfl

theorem exec50 (pr : Profile) (live : s.ms = none) (ht : t = step (i50 pr) s) :
    t.rip = s.rip + addr 7 ∧ t.ms = none ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem ∧ t.regs.get .rax = (s.mem.readSize .q (s.regs.get .rdi + (match (generalizing := false) pr with | .mainPhase => 2687304 | .mainAltair => 2687304 | .mainBellatrix => 2687304 | .mainElectra => 2687304 | .mainGloas => 2687304 | .miniPhase => 6984 | .miniAltair => 6984 | .miniBellatrix => 6984 | .miniElectra => 6984 | .miniGloas => 6984))) ∧
      ∀ g, g ≠ .rax → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  cases pr
  all_goals simp [X86.step,i50,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval]
  all_goals repeat' apply And.intro
  all_goals first | exact live | rfl | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem exec57 (pr : Profile) (live : s.ms = none) (ht : t = step (i57 pr) s) :
    t.rip = s.rip + addr 7 ∧ t.ms = none ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem ∧ t.regs.get .rax = (s.regs.get .rax) - (s.mem.readSize .q (s.regs.get .rdi + (match (generalizing := false) pr with | .mainPhase => 524600 | .mainAltair => 524600 | .mainBellatrix => 524600 | .mainElectra => 524600 | .mainGloas => 524600 | .miniPhase => 4408 | .miniAltair => 4408 | .miniBellatrix => 4408 | .miniElectra => 4408 | .miniGloas => 4408))) ∧
      ∀ g, g ≠ .rax → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  cases pr
  all_goals simp [X86.step,i57,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval]
  all_goals repeat' apply And.intro
  all_goals first | exact live | rfl | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem exec64 (live : s.ms = none) (ht : t = step i64 s) :
    t.rip = s.rip + addr 4 ∧ t.ms = none ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem ∧ t.regs.get .rax = (s.regs.get .rax) >>> 3 ∧
      ∀ g, g ≠ .rax → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  all_goals simp [X86.step,i64,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval]
  all_goals repeat' apply And.intro
  all_goals first | exact live | rfl | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem exec68 (live : s.ms = none) (ht : t = step i68 s) :
    t.rip = s.rip + addr 3 ∧ t.ms = none ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem ∧ t.flags.cf = decide ((s.regs.get .r8).toNat < (s.regs.get .rax).toNat) ∧ t.regs = s.regs := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  all_goals simp [X86.step,i68,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval]
  all_goals repeat' apply And.intro
  all_goals first | exact live | rfl

end Lantern.Proofs.X86_64.AddValidatorToRegistry

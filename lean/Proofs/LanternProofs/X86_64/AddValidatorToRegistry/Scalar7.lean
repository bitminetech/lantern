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


theorem exec237 (live : s.ms = none) (ht : t = step i237 s) :
    t.rip = s.rip + addr 3 ∧ t.ms = none ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem ∧ t.regs.get .r10 = (s.regs.get .r10) + (s.regs.get .rdi) ∧
      ∀ g, g ≠ .r10 → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  all_goals simp [X86.step,i237,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval]
  all_goals repeat' apply And.intro
  all_goals first | exact live | rfl | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem exec240 (live : s.ms = none) (ht : t = step i240 s) :
    t.rip = s.rip + addr 3 ∧ t.ms = none ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem.writeSize .q (s.regs.get .r10 + 0) (s.regs.get .rax) ∧ t.regs = s.regs := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  all_goals simp [X86.step,i240,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval]
  all_goals repeat' apply And.intro
  all_goals first | exact live | rfl

theorem exec243 (pr : Profile) (live : s.ms = none) (ht : t = step (i243 pr) s) :
    t.rip = s.rip + addr 7 ∧ t.ms = none ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem.writeSize .q (s.regs.get .rdi + (match (generalizing := false) pr with | .mainPhase => 2687472 | .mainAltair => 2687472 | .mainBellatrix => 2687472 | .mainElectra => 2687472 | .mainGloas => 2687472 | .miniPhase => 7152 | .miniAltair => 7152 | .miniBellatrix => 7152 | .miniElectra => 7152 | .miniGloas => 7152)) (s.regs.get .r9) ∧ t.regs = s.regs := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  cases pr
  all_goals simp [X86.step,i243,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval]
  all_goals repeat' apply And.intro
  all_goals first | exact live | rfl

theorem exec250 (live : s.ms = none) (ht : t = step i250 s) :
    t.rip = s.rip + addr 3 ∧ t.ms = none ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem ∧ t.regs.get .r10 = (s.regs.get .r8) ∧
      ∀ g, g ≠ .r10 → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  all_goals simp [X86.step,i250,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval]
  all_goals repeat' apply And.intro
  all_goals first | exact live | rfl | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem exec253 (live : s.ms = none) (ht : t = step i253 s) :
    t.rip = s.rip + addr 4 ∧ t.ms = none ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem ∧ t.regs.get .r10 = (s.regs.get .r10) <<< 3 ∧
      ∀ g, g ≠ .r10 → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  all_goals simp [X86.step,i253,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval]
  all_goals repeat' apply And.intro
  all_goals first | exact live | rfl | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem exec257 (pr : Profile) (live : s.ms = none) (ht : t = step (i257 pr) s) :
    t.rip = s.rip + addr 7 ∧ t.ms = none ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem ∧ t.regs.get .r10 = (s.regs.get .r10) + (s.mem.readSize .q (s.regs.get .rdi + (match (generalizing := false) pr with | .mainPhase => 524600 | .mainAltair => 524600 | .mainBellatrix => 524600 | .mainElectra => 524600 | .mainGloas => 524600 | .miniPhase => 4408 | .miniAltair => 4408 | .miniBellatrix => 4408 | .miniElectra => 4408 | .miniGloas => 4408))) ∧
      ∀ g, g ≠ .r10 → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  cases pr
  all_goals simp [X86.step,i257,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval]
  all_goals repeat' apply And.intro
  all_goals first | exact live | rfl | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

end Lantern.Proofs.X86_64.AddValidatorToRegistry

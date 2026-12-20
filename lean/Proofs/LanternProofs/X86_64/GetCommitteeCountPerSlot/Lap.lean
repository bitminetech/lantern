import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.X86_64.GetCommitteeCountPerSlot.Basic

import LanternProofs.X86_64.ActivationChurn.Witness

namespace Lantern.Proofs.X86_64.GetCommitteeCountPerSlot

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetCommitteeCountPerSlot
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000


open lantern_get_seed (fnAccessList fnAccessOf span_iff)
variable {e : Setup} {a : Args} {m : Lantern.Reference.Memory} {s t b : Cpu} {i j p n : Nat}


set_option linter.unusedSimpArgs false
set_option maxHeartbeats 5000000
attribute [local irreducible] seed count tally total cursor answer
def beginAt (pr : Preset) := if pr = .mainnet then 408 else 405
abbrev pos (e : Setup) (off : Nat) := beginAt e.pr + off

def lapLog (e : Setup) (x : Lap) : Log :=
  [entry e (pos e 0) i408,entry e (pos e 4) i412] ++
  (if x.started then [entry e (pos e 6) i414,entry e (pos e 10) i418] else []) ++
  (if x.active then [entry e (pos e 12) i420,entry e (pos e 15) (i423 e.pr),
    entry e (pos e 21) i429] else []) ++
  if x.saturated then [] else [entry e (pos e 23) i431,entry e (pos e 30) i438,entry e (pos e 33) i441]

def lapAccess (x : Lap) := [rd (x.ptr+104) 8] ++ if x.started then [rd (x.ptr+112) 8] else []

theorem lapCost (e : Setup) (x : Lap) : (lapLog e x).length ≤ 10 := by
  unfold lapLog
  split_ifs <;> simp

theorem routeCost (e : Setup) (sc : Scanning m a i) :
    ((route m a i).flatMap (lapLog e)).length ≤ 10*(total m a - i) :=
  route_cost sc _ fun _ _ => lapCost _ _

theorem exec408 (x y : Val) (hx : s.mem.readSize .q (s.regs.get .r9 + 104) = x) (hy : s.regs.get .r8 = y) (live : s.ms = none) (ht : t = step i408 s) :
    t.rip = s.rip + addr 4 ∧ t.ms = none ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem ∧ Cc.eval .a t.flags = decide (y.toNat < x.toNat) ∧
    t.regs = s.regs := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  subst x;subst y
  simp [X86.step,i408,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.dec,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval]
  repeat' apply And.intro
  all_goals first | exact live | (apply Bool.eq_iff_iff.mpr;simp;bv_omega)

theorem exec414 (x y : Val) (hx : s.regs.get .r8 = x) (hy : s.mem.readSize .q (s.regs.get .r9 + 112) = y) (live : s.ms = none) (ht : t = step i414 s) :
    t.rip = s.rip + addr 4 ∧ t.ms = none ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem ∧ Cc.eval .ae t.flags = decide (y.toNat ≤ x.toNat) ∧
    t.regs = s.regs := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  subst x;subst y
  simp [X86.step,i414,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.dec,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval]
  repeat' apply And.intro
  all_goals first | exact live | (apply Bool.eq_iff_iff.mpr;simp)

theorem exec420 (live : s.ms = none) (ht : t = step i420 s) :
    t.rip = s.rip + addr 3 ∧ t.ms = none ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem ∧ t.regs.get .rax = s.regs.get .rax + 1 ∧
    ∀ g, g ≠ .rax → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  simp [X86.step,i420,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.dec,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval]
  repeat' apply And.intro
  all_goals first | exact live | rfl | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem exec423 (pr : Preset) (live : s.ms = none) (ht : t = step (i423 pr) s) :
    t.rip = s.rip + addr 6 ∧ t.ms = none ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem ∧ Cc.eval .ae t.flags = decide (cutoff pr ≤ (s.regs.get .rax).toNat) ∧
    t.regs = s.regs := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  cases pr
  all_goals simp [X86.step,i423,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.dec,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval]
  repeat' apply And.intro
  all_goals first | exact live | (apply Bool.eq_iff_iff.mpr;simp;simp [cutoff,maximum,divisorShift])

theorem exec431 (live : s.ms = none) (ht : t = step i431 s) :
    t.rip = s.rip + addr 7 ∧ t.ms = none ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem ∧ t.regs.get .r9 = s.regs.get .r9 + 128 ∧
    ∀ g, g ≠ .r9 → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  simp [X86.step,i431,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.dec,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval]
  repeat' apply And.intro
  all_goals first | exact live | rfl | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem exec438 (live : s.ms = none) (ht : t = step i438 s) :
    t.rip = s.rip + addr 3 ∧ t.ms = none ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem ∧ t.regs.get .rcx = s.regs.get .rcx - 1 ∧ Cc.eval .ne t.flags = decide (s.regs.get .rcx - 1 ≠ 0) ∧
    ∀ g, g ≠ .rcx → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  simp [X86.step,i438,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.dec,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval]
  repeat' apply And.intro
  all_goals first | exact live | rfl | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)


end Lantern.Proofs.X86_64.GetCommitteeCountPerSlot

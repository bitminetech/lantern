import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.X86_64.GetCommitteeCountPerSlot.CopyKey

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


attribute [local irreducible] count seed answer total stride payload
set_option maxHeartbeats 8000000

set_option linter.unusedSimpArgs false

theorem exec17 (live : s.ms = none) (ht : t = step i17 s) :
    t.rip = s.rip + addr 3 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧ t.mem = s.mem ∧
    (t.regs.get .rbx = s.regs.get .rdi) ∧ ∀ g, g ≠ .rbx → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  simp [X86.step,i17,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval,Lantern.X86_64.StateCopySize.mulExact]
  repeat' apply And.intro
  all_goals first | exact live | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem step17 (ha : Admitted e m a) (h : Ready e 17 s) :
    ∃ t, Ready e 20 t ∧ Segment e s t [entry e 17 i17] [] ∧
      t.regs.get .rbx = s.regs.get .rdi ∧ (∀ k, k ≠ .rbx → t.regs.get k = s.regs.get k) ∧ t.mem = s.mem := by
  generalize eq : step i17 s = t
  obtain ⟨pc,live,df,mem,value,regs⟩ := exec17 h.live eq.symm
  exact ⟨t,h.change pc live df mem (regs _ (by decide)),single ha h i17 rfl (by cases e.pr <;> decide)
    ⟨rfl,rfl⟩ eq.symm rfl,value,regs,mem⟩

theorem exec20 (live : s.ms = none) (ht : t = step i20 s) :
    t.rip = s.rip + addr 3 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧ t.mem = s.mem ∧
    (t.regs.get .rbp = s.regs.get .rsi) ∧ ∀ g, g ≠ .rbp → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  simp [X86.step,i20,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval,Lantern.X86_64.StateCopySize.mulExact]
  repeat' apply And.intro
  all_goals first | exact live | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem step20 (ha : Admitted e m a) (h : Ready e 20 s) :
    ∃ t, Ready e 23 t ∧ Segment e s t [entry e 20 i20] [] ∧
      t.regs.get .rbp = s.regs.get .rsi ∧ (∀ k, k ≠ .rbp → t.regs.get k = s.regs.get k) ∧ t.mem = s.mem := by
  generalize eq : step i20 s = t
  obtain ⟨pc,live,df,mem,value,regs⟩ := exec20 h.live eq.symm
  exact ⟨t,h.change pc live df mem (regs _ (by decide)),single ha h i20 rfl (by cases e.pr <;> decide)
    ⟨rfl,rfl⟩ eq.symm rfl,value,regs,mem⟩

theorem exec23 (live : s.ms = none) (ht : t = step i23 s) :
    t.rip = s.rip + addr 3 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧ t.mem = s.mem ∧
    (t.regs.get .r15 = s.regs.get .rdx) ∧ ∀ g, g ≠ .r15 → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  simp [X86.step,i23,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval,Lantern.X86_64.StateCopySize.mulExact]
  repeat' apply And.intro
  all_goals first | exact live | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem step23 (ha : Admitted e m a) (h : Ready e 23 s) :
    ∃ t, Ready e 26 t ∧ Segment e s t [entry e 23 i23] [] ∧
      t.regs.get .r15 = s.regs.get .rdx ∧ (∀ k, k ≠ .r15 → t.regs.get k = s.regs.get k) ∧ t.mem = s.mem := by
  generalize eq : step i23 s = t
  obtain ⟨pc,live,df,mem,value,regs⟩ := exec23 h.live eq.symm
  exact ⟨t,h.change pc live df mem (regs _ (by decide)),single ha h i23 rfl (by cases e.pr <;> decide)
    ⟨rfl,rfl⟩ eq.symm rfl,value,regs,mem⟩

theorem exec26 (live : s.ms = none) (ht : t = step i26 s) :
    t.rip = s.rip + addr 3 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧ t.mem = s.mem ∧
    (t.regs.get .r12 = s.regs.get .rcx) ∧ ∀ g, g ≠ .r12 → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  simp [X86.step,i26,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval,Lantern.X86_64.StateCopySize.mulExact]
  repeat' apply And.intro
  all_goals first | exact live | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem step26 (ha : Admitted e m a) (h : Ready e 26 s) :
    ∃ t, Ready e 29 t ∧ Segment e s t [entry e 26 i26] [] ∧
      t.regs.get .r12 = s.regs.get .rcx ∧ (∀ k, k ≠ .r12 → t.regs.get k = s.regs.get k) ∧ t.mem = s.mem := by
  generalize eq : step i26 s = t
  obtain ⟨pc,live,df,mem,value,regs⟩ := exec26 h.live eq.symm
  exact ⟨t,h.change pc live df mem (regs _ (by decide)),single ha h i26 rfl (by cases e.pr <;> decide)
    ⟨rfl,rfl⟩ eq.symm rfl,value,regs,mem⟩

theorem exec29 (live : s.ms = none) (ht : t = step i29 s) :
    t.rip = s.rip + addr 3 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧ t.mem = s.mem ∧
    (t.regs.get .r13 = s.regs.get .r8) ∧ ∀ g, g ≠ .r13 → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  simp [X86.step,i29,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval,Lantern.X86_64.StateCopySize.mulExact]
  repeat' apply And.intro
  all_goals first | exact live | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem step29 (ha : Admitted e m a) (h : Ready e 29 s) :
    ∃ t, Ready e 32 t ∧ Segment e s t [entry e 29 i29] [] ∧
      t.regs.get .r13 = s.regs.get .r8 ∧ (∀ k, k ≠ .r13 → t.regs.get k = s.regs.get k) ∧ t.mem = s.mem := by
  generalize eq : step i29 s = t
  obtain ⟨pc,live,df,mem,value,regs⟩ := exec29 h.live eq.symm
  exact ⟨t,h.change pc live df mem (regs _ (by decide)),single ha h i29 rfl (by cases e.pr <;> decide)
    ⟨rfl,rfl⟩ eq.symm rfl,value,regs,mem⟩

theorem exec39 (live : s.ms = none) (ht : t = step i39 s) :
    t.rip = s.rip + addr 8 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧ t.mem = s.mem ∧
    (t.regs.get .r10 = s.regs.get .r10 * 8 + 24) ∧ ∀ g, g ≠ .r10 → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  simp [X86.step,i39,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval,Lantern.X86_64.StateCopySize.mulExact]
  repeat' apply And.intro
  all_goals first | exact live | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem step39 (ha : Admitted e m a) (h : Ready e 39 s) :
    ∃ t, Ready e 47 t ∧ Segment e s t [entry e 39 i39] [] ∧
      t.regs.get .r10 = s.regs.get .r10 * 8 + 24 ∧ (∀ k, k ≠ .r10 → t.regs.get k = s.regs.get k) ∧ t.mem = s.mem := by
  generalize eq : step i39 s = t
  obtain ⟨pc,live,df,mem,value,regs⟩ := exec39 h.live eq.symm
  exact ⟨t,h.change pc live df mem (regs _ (by decide)),single ha h i39 rfl (by cases e.pr <;> decide)
    ⟨rfl,rfl⟩ eq.symm rfl,value,regs,mem⟩

theorem exec47 (live : s.ms = none) (ht : t = step i47 s) :
    t.rip = s.rip + addr 4 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧ t.mem = s.mem ∧
    (t.regs.get .r10 = s.regs.get .r10) ∧ ∀ g, g ≠ .r10 → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  simp [X86.step,i47,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval,Lantern.X86_64.StateCopySize.mulExact]
  repeat' apply And.intro
  all_goals first | exact live | rfl | (intro g hg; cases g <;> rfl)

theorem step47 (ha : Admitted e m a) (h : Ready e 47 s) :
    ∃ t, Ready e 51 t ∧ Segment e s t [entry e 47 i47] [] ∧
      t.regs.get .r10 = s.regs.get .r10 ∧ (∀ k, k ≠ .r10 → t.regs.get k = s.regs.get k) ∧ t.mem = s.mem := by
  generalize eq : step i47 s = t
  obtain ⟨pc,live,df,mem,value,regs⟩ := exec47 h.live eq.symm
  exact ⟨t,h.change pc live df mem (regs _ (by decide)),single ha h i47 rfl (by cases e.pr <;> decide)
    ⟨rfl,rfl⟩ eq.symm rfl,value,regs,mem⟩

theorem exec51 (live : s.ms = none) (ht : t = step i51 s) :
    t.rip = s.rip + addr 7 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧ t.mem = s.mem ∧
    (t.regs.get .r11 = 1048576) ∧ ∀ g, g ≠ .r11 → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  simp [X86.step,i51,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval,Lantern.X86_64.StateCopySize.mulExact]
  repeat' apply And.intro
  all_goals first | exact live | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem step51 (ha : Admitted e m a) (h : Ready e 51 s) :
    ∃ t, Ready e 58 t ∧ Segment e s t [entry e 51 i51] [] ∧
      t.regs.get .r11 = 1048576 ∧ (∀ k, k ≠ .r11 → t.regs.get k = s.regs.get k) ∧ t.mem = s.mem := by
  generalize eq : step i51 s = t
  obtain ⟨pc,live,df,mem,value,regs⟩ := exec51 h.live eq.symm
  exact ⟨t,h.change pc live df mem (regs _ (by decide)),single ha h i51 rfl (by cases e.pr <;> decide)
    ⟨rfl,rfl⟩ eq.symm rfl,value,regs,mem⟩

theorem exec58 (live : s.ms = none) (ht : t = step i58 s) :
    t.rip = s.rip + addr 3 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧ t.mem = s.mem ∧
    (t.regs.get .r10 = s.regs.get .r10 + s.regs.get .r11) ∧ ∀ g, g ≠ .r10 → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  simp [X86.step,i58,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval,Lantern.X86_64.StateCopySize.mulExact]
  repeat' apply And.intro
  all_goals first | exact live | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem step58 (ha : Admitted e m a) (h : Ready e 58 s) :
    ∃ t, Ready e 61 t ∧ Segment e s t [entry e 58 i58] [] ∧
      t.regs.get .r10 = s.regs.get .r10 + s.regs.get .r11 ∧ (∀ k, k ≠ .r10 → t.regs.get k = s.regs.get k) ∧ t.mem = s.mem := by
  generalize eq : step i58 s = t
  obtain ⟨pc,live,df,mem,value,regs⟩ := exec58 h.live eq.symm
  exact ⟨t,h.change pc live df mem (regs _ (by decide)),single ha h i58 rfl (by cases e.pr <;> decide)
    ⟨rfl,rfl⟩ eq.symm rfl,value,regs,mem⟩

theorem exec80 (live : s.ms = none) (ht : t = step i80 s) :
    t.rip = s.rip + addr 3 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧ t.mem = s.mem ∧
    (t.regs.get .rdi = s.regs.get .rbx) ∧ ∀ g, g ≠ .rdi → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  simp [X86.step,i80,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval,Lantern.X86_64.StateCopySize.mulExact]
  repeat' apply And.intro
  all_goals first | exact live | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem step80 (ha : Admitted e m a) (h : Ready e 80 s) :
    ∃ t, Ready e 83 t ∧ Segment e s t [entry e 80 i80] [] ∧
      t.regs.get .rdi = s.regs.get .rbx ∧ (∀ k, k ≠ .rdi → t.regs.get k = s.regs.get k) ∧ t.mem = s.mem := by
  generalize eq : step i80 s = t
  obtain ⟨pc,live,df,mem,value,regs⟩ := exec80 h.live eq.symm
  exact ⟨t,h.change pc live df mem (regs _ (by decide)),single ha h i80 rfl (by cases e.pr <;> decide)
    ⟨rfl,rfl⟩ eq.symm rfl,value,regs,mem⟩

theorem exec83 (live : s.ms = none) (ht : t = step i83 s) :
    t.rip = s.rip + addr 3 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧ t.mem = s.mem ∧
    (t.regs.get .rsi = s.regs.get .rbp) ∧ ∀ g, g ≠ .rsi → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  simp [X86.step,i83,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval,Lantern.X86_64.StateCopySize.mulExact]
  repeat' apply And.intro
  all_goals first | exact live | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem step83 (ha : Admitted e m a) (h : Ready e 83 s) :
    ∃ t, Ready e 86 t ∧ Segment e s t [entry e 83 i83] [] ∧
      t.regs.get .rsi = s.regs.get .rbp ∧ (∀ k, k ≠ .rsi → t.regs.get k = s.regs.get k) ∧ t.mem = s.mem := by
  generalize eq : step i83 s = t
  obtain ⟨pc,live,df,mem,value,regs⟩ := exec83 h.live eq.symm
  exact ⟨t,h.change pc live df mem (regs _ (by decide)),single ha h i83 rfl (by cases e.pr <;> decide)
    ⟨rfl,rfl⟩ eq.symm rfl,value,regs,mem⟩

theorem exec86 (live : s.ms = none) (ht : t = step i86 s) :
    t.rip = s.rip + addr 5 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧ t.mem = s.mem ∧
    (t.regs.get .rdx = s.regs.get .rsp + 32) ∧ ∀ g, g ≠ .rdx → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  simp [X86.step,i86,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval,Lantern.X86_64.StateCopySize.mulExact]
  repeat' apply And.intro
  all_goals first | exact live | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem step86 (ha : Admitted e m a) (h : Ready e 86 s) :
    ∃ t, Ready e 91 t ∧ Segment e s t [entry e 86 i86] [] ∧
      t.regs.get .rdx = s.regs.get .rsp + 32 ∧ (∀ k, k ≠ .rdx → t.regs.get k = s.regs.get k) ∧ t.mem = s.mem := by
  generalize eq : step i86 s = t
  obtain ⟨pc,live,df,mem,value,regs⟩ := exec86 h.live eq.symm
  exact ⟨t,h.change pc live df mem (regs _ (by decide)),single ha h i86 rfl (by cases e.pr <;> decide)
    ⟨rfl,rfl⟩ eq.symm rfl,value,regs,mem⟩

theorem exec98 (live : s.ms = none) (ht : t = step i98 s) :
    t.rip = s.rip + addr 3 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧ t.mem = s.mem ∧
    (t.regs.get .rcx = s.regs.get .rdx) ∧ ∀ g, g ≠ .rcx → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  simp [X86.step,i98,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval,Lantern.X86_64.StateCopySize.mulExact]
  repeat' apply And.intro
  all_goals first | exact live | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem step98 (ha : Admitted e m a) (h : Ready e 98 s) :
    ∃ t, Ready e 101 t ∧ Segment e s t [entry e 98 i98] [] ∧
      t.regs.get .rcx = s.regs.get .rdx ∧ (∀ k, k ≠ .rcx → t.regs.get k = s.regs.get k) ∧ t.mem = s.mem := by
  generalize eq : step i98 s = t
  obtain ⟨pc,live,df,mem,value,regs⟩ := exec98 h.live eq.symm
  exact ⟨t,h.change pc live df mem (regs _ (by decide)),single ha h i98 rfl (by cases e.pr <;> decide)
    ⟨rfl,rfl⟩ eq.symm rfl,value,regs,mem⟩

theorem exec101 (live : s.ms = none) (ht : t = step i101 s) :
    t.rip = s.rip + addr 4 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧ t.mem = s.mem ∧
    (t.regs.get .rdx = s.regs.get .rdx + 32) ∧ ∀ g, g ≠ .rdx → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  simp [X86.step,i101,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval,Lantern.X86_64.StateCopySize.mulExact]
  repeat' apply And.intro
  all_goals first | exact live | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem step101 (ha : Admitted e m a) (h : Ready e 101 s) :
    ∃ t, Ready e 105 t ∧ Segment e s t [entry e 101 i101] [] ∧
      t.regs.get .rdx = s.regs.get .rdx + 32 ∧ (∀ k, k ≠ .rdx → t.regs.get k = s.regs.get k) ∧ t.mem = s.mem := by
  generalize eq : step i101 s = t
  obtain ⟨pc,live,df,mem,value,regs⟩ := exec101 h.live eq.symm
  exact ⟨t,h.change pc live df mem (regs _ (by decide)),single ha h i101 rfl (by cases e.pr <;> decide)
    ⟨rfl,rfl⟩ eq.symm rfl,value,regs,mem⟩

theorem exec119 (live : s.ms = none) (ht : t = step i119 s) :
    t.rip = s.rip + addr 3 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧ t.mem = s.mem ∧
    (t.regs.get .rdi = s.regs.get .rbx) ∧ ∀ g, g ≠ .rdi → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  simp [X86.step,i119,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval,Lantern.X86_64.StateCopySize.mulExact]
  repeat' apply And.intro
  all_goals first | exact live | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem step119 (ha : Admitted e m a) (h : Ready e 119 s) :
    ∃ t, Ready e 122 t ∧ Segment e s t [entry e 119 i119] [] ∧
      t.regs.get .rdi = s.regs.get .rbx ∧ (∀ k, k ≠ .rdi → t.regs.get k = s.regs.get k) ∧ t.mem = s.mem := by
  generalize eq : step i119 s = t
  obtain ⟨pc,live,df,mem,value,regs⟩ := exec119 h.live eq.symm
  exact ⟨t,h.change pc live df mem (regs _ (by decide)),single ha h i119 rfl (by cases e.pr <;> decide)
    ⟨rfl,rfl⟩ eq.symm rfl,value,regs,mem⟩

theorem exec122 (live : s.ms = none) (ht : t = step i122 s) :
    t.rip = s.rip + addr 3 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧ t.mem = s.mem ∧
    (t.regs.get .rsi = s.regs.get .rbp) ∧ ∀ g, g ≠ .rsi → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  simp [X86.step,i122,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval,Lantern.X86_64.StateCopySize.mulExact]
  repeat' apply And.intro
  all_goals first | exact live | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem step122 (ha : Admitted e m a) (h : Ready e 122 s) :
    ∃ t, Ready e 125 t ∧ Segment e s t [entry e 122 i122] [] ∧
      t.regs.get .rsi = s.regs.get .rbp ∧ (∀ k, k ≠ .rsi → t.regs.get k = s.regs.get k) ∧ t.mem = s.mem := by
  generalize eq : step i122 s = t
  obtain ⟨pc,live,df,mem,value,regs⟩ := exec122 h.live eq.symm
  exact ⟨t,h.change pc live df mem (regs _ (by decide)),single ha h i122 rfl (by cases e.pr <;> decide)
    ⟨rfl,rfl⟩ eq.symm rfl,value,regs,mem⟩

theorem exec125 (live : s.ms = none) (ht : t = step i125 s) :
    t.rip = s.rip + addr 5 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧ t.mem = s.mem ∧
    (t.regs.get .rdx = s.regs.get .rsp + 32) ∧ ∀ g, g ≠ .rdx → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  simp [X86.step,i125,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval,Lantern.X86_64.StateCopySize.mulExact]
  repeat' apply And.intro
  all_goals first | exact live | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem step125 (ha : Admitted e m a) (h : Ready e 125 s) :
    ∃ t, Ready e 130 t ∧ Segment e s t [entry e 125 i125] [] ∧
      t.regs.get .rdx = s.regs.get .rsp + 32 ∧ (∀ k, k ≠ .rdx → t.regs.get k = s.regs.get k) ∧ t.mem = s.mem := by
  generalize eq : step i125 s = t
  obtain ⟨pc,live,df,mem,value,regs⟩ := exec125 h.live eq.symm
  exact ⟨t,h.change pc live df mem (regs _ (by decide)),single ha h i125 rfl (by cases e.pr <;> decide)
    ⟨rfl,rfl⟩ eq.symm rfl,value,regs,mem⟩

theorem exec144 (live : s.ms = none) (ht : t = step i144 s) :
    t.rip = s.rip + addr 3 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧ t.mem = s.mem ∧
    (t.regs.get .rdi = s.regs.get .r15) ∧ ∀ g, g ≠ .rdi → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  simp [X86.step,i144,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval,Lantern.X86_64.StateCopySize.mulExact]
  repeat' apply And.intro
  all_goals first | exact live | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem step144 (ha : Admitted e m a) (h : Ready e 144 s) :
    ∃ t, Ready e 147 t ∧ Segment e s t [entry e 144 i144] [] ∧
      t.regs.get .rdi = s.regs.get .r15 ∧ (∀ k, k ≠ .rdi → t.regs.get k = s.regs.get k) ∧ t.mem = s.mem := by
  generalize eq : step i144 s = t
  obtain ⟨pc,live,df,mem,value,regs⟩ := exec144 h.live eq.symm
  exact ⟨t,h.change pc live df mem (regs _ (by decide)),single ha h i144 rfl (by cases e.pr <;> decide)
    ⟨rfl,rfl⟩ eq.symm rfl,value,regs,mem⟩

theorem exec151 (live : s.ms = none) (ht : t = step i151 s) :
    t.rip = s.rip + addr 5 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧ t.mem = s.mem ∧
    (t.regs.get .rdx = s.regs.get .rsp + 32) ∧ ∀ g, g ≠ .rdx → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  simp [X86.step,i151,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval,Lantern.X86_64.StateCopySize.mulExact]
  repeat' apply And.intro
  all_goals first | exact live | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem step151 (ha : Admitted e m a) (h : Ready e 151 s) :
    ∃ t, Ready e 156 t ∧ Segment e s t [entry e 151 i151] [] ∧
      t.regs.get .rdx = s.regs.get .rsp + 32 ∧ (∀ k, k ≠ .rdx → t.regs.get k = s.regs.get k) ∧ t.mem = s.mem := by
  generalize eq : step i151 s = t
  obtain ⟨pc,live,df,mem,value,regs⟩ := exec151 h.live eq.symm
  exact ⟨t,h.change pc live df mem (regs _ (by decide)),single ha h i151 rfl (by cases e.pr <;> decide)
    ⟨rfl,rfl⟩ eq.symm rfl,value,regs,mem⟩

theorem exec156 (live : s.ms = none) (ht : t = step i156 s) :
    t.rip = s.rip + addr 8 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧ t.mem = s.mem ∧
    (t.regs.get .rcx = s.regs.get .rsp + 128) ∧ ∀ g, g ≠ .rcx → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  simp [X86.step,i156,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval,Lantern.X86_64.StateCopySize.mulExact]
  repeat' apply And.intro
  all_goals first | exact live | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem step156 (ha : Admitted e m a) (h : Ready e 156 s) :
    ∃ t, Ready e 164 t ∧ Segment e s t [entry e 156 i156] [] ∧
      t.regs.get .rcx = s.regs.get .rsp + 128 ∧ (∀ k, k ≠ .rcx → t.regs.get k = s.regs.get k) ∧ t.mem = s.mem := by
  generalize eq : step i156 s = t
  obtain ⟨pc,live,df,mem,value,regs⟩ := exec156 h.live eq.symm
  exact ⟨t,h.change pc live df mem (regs _ (by decide)),single ha h i156 rfl (by cases e.pr <;> decide)
    ⟨rfl,rfl⟩ eq.symm rfl,value,regs,mem⟩

theorem exec282 (live : s.ms = none) (ht : t = step i282 s) :
    t.rip = s.rip + addr 8 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧ t.mem = s.mem ∧
    (t.regs.get .rax = s.regs.get .rax * 8 + 152) ∧ ∀ g, g ≠ .rax → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  simp [X86.step,i282,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval,Lantern.X86_64.StateCopySize.mulExact]
  repeat' apply And.intro
  all_goals first | exact live | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem step282 (ha : Admitted e m a) (h : Ready e 282 s) :
    ∃ t, Ready e 290 t ∧ Segment e s t [entry e 282 i282] [] ∧
      t.regs.get .rax = s.regs.get .rax * 8 + 152 ∧ (∀ k, k ≠ .rax → t.regs.get k = s.regs.get k) ∧ t.mem = s.mem := by
  generalize eq : step i282 s = t
  obtain ⟨pc,live,df,mem,value,regs⟩ := exec282 h.live eq.symm
  exact ⟨t,h.change pc live df mem (regs _ (by decide)),single ha h i282 rfl (by cases e.pr <;> decide)
    ⟨rfl,rfl⟩ eq.symm rfl,value,regs,mem⟩

theorem exec294 (live : s.ms = none) (ht : t = step i294 s) :
    t.rip = s.rip + addr 4 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧ t.mem = s.mem ∧
    (t.regs.get .rdi = s.regs.get .rdi + 24) ∧ ∀ g, g ≠ .rdi → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  simp [X86.step,i294,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval,Lantern.X86_64.StateCopySize.mulExact]
  repeat' apply And.intro
  all_goals first | exact live | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem step294 (ha : Admitted e m a) (h : Ready e 294 s) :
    ∃ t, Ready e 298 t ∧ Segment e s t [entry e 294 i294] [] ∧
      t.regs.get .rdi = s.regs.get .rdi + 24 ∧ (∀ k, k ≠ .rdi → t.regs.get k = s.regs.get k) ∧ t.mem = s.mem := by
  generalize eq : step i294 s = t
  obtain ⟨pc,live,df,mem,value,regs⟩ := exec294 h.live eq.symm
  exact ⟨t,h.change pc live df mem (regs _ (by decide)),single ha h i294 rfl (by cases e.pr <;> decide)
    ⟨rfl,rfl⟩ eq.symm rfl,value,regs,mem⟩

theorem exec305 (live : s.ms = none) (ht : t = step i305 s) :
    t.rip = s.rip + addr 3 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧ t.mem = s.mem ∧
    (t.regs.get .rsi = s.regs.get .rcx) ∧ ∀ g, g ≠ .rsi → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  simp [X86.step,i305,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval,Lantern.X86_64.StateCopySize.mulExact]
  repeat' apply And.intro
  all_goals first | exact live | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem step305 (ha : Admitted e m a) (h : Ready e 305 s) :
    ∃ t, Ready e 308 t ∧ Segment e s t [entry e 305 i305] [] ∧
      t.regs.get .rsi = s.regs.get .rcx ∧ (∀ k, k ≠ .rsi → t.regs.get k = s.regs.get k) ∧ t.mem = s.mem := by
  generalize eq : step i305 s = t
  obtain ⟨pc,live,df,mem,value,regs⟩ := exec305 h.live eq.symm
  exact ⟨t,h.change pc live df mem (regs _ (by decide)),single ha h i305 rfl (by cases e.pr <;> decide)
    ⟨rfl,rfl⟩ eq.symm rfl,value,regs,mem⟩

theorem exec308 (live : s.ms = none) (ht : t = step i308 s) :
    t.rip = s.rip + addr 7 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧ t.mem = s.mem ∧
    (t.regs.get .rdx = s.regs.get .rcx + 128) ∧ ∀ g, g ≠ .rdx → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  simp [X86.step,i308,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval,Lantern.X86_64.StateCopySize.mulExact]
  repeat' apply And.intro
  all_goals first | exact live | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem step308 (ha : Admitted e m a) (h : Ready e 308 s) :
    ∃ t, Ready e 315 t ∧ Segment e s t [entry e 308 i308] [] ∧
      t.regs.get .rdx = s.regs.get .rcx + 128 ∧ (∀ k, k ≠ .rdx → t.regs.get k = s.regs.get k) ∧ t.mem = s.mem := by
  generalize eq : step i308 s = t
  obtain ⟨pc,live,df,mem,value,regs⟩ := exec308 h.live eq.symm
  exact ⟨t,h.change pc live df mem (regs _ (by decide)),single ha h i308 rfl (by cases e.pr <;> decide)
    ⟨rfl,rfl⟩ eq.symm rfl,value,regs,mem⟩

end Lantern.Proofs.X86_64.GetCommitteeCountPerSlot

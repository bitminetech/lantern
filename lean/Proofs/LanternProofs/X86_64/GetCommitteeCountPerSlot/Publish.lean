import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.X86_64.GetCommitteeCountPerSlot.Return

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
theorem code0 (live : s.ms = none) (ht : t = step i475 s) :
    t.rip = s.rip + addr 2 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧ t.mem = s.mem ∧
    (t.regs.get .rax = 0) ∧ ∀ g, g ≠ .rax → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  simp [X86.step,i475,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval,Lantern.X86_64.StateCopySize.mulExact]
  repeat' apply And.intro
  all_goals first | rfl | exact live | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem status0 (ha : Admitted e m a) (h : Ready e (pos e 67) s) :
    ∃ t, Ready e (restorePC e false 0) t ∧ Segment e s t [entry e (pos e 67) i475] [] ∧
      t.regs.get .rax = 0 ∧ (∀ k, k ≠ .rax → t.regs.get k = s.regs.get k) ∧ t.mem = s.mem := by
  generalize eq : step i475 s = t
  obtain ⟨pc,live,df,mem,value,regs⟩ := code0 h.live eq.symm
  exact ⟨t,h.change pc live df mem (regs _ (by decide)),single ha h i475 (by unfold pos beginAt;cases e.pr <;> rfl)
    (by unfold pos beginAt;cases e.pr <;> decide) ⟨rfl,rfl⟩ eq.symm rfl,value,regs,mem⟩

theorem code1 (live : s.ms = none) (ht : t = step i495 s) :
    t.rip = s.rip + addr 5 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧ t.mem = s.mem ∧
    (t.regs.get .rax = 1) ∧ ∀ g, g ≠ .rax → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  simp [X86.step,i495,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval,Lantern.X86_64.StateCopySize.mulExact]
  repeat' apply And.intro
  all_goals first | rfl | exact live | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem status1 (ha : Admitted e m a) (h : Ready e (shortPC e) s) :
    ∃ t, Ready e (restorePC e true 0) t ∧ Segment e s t [entry e (shortPC e) i495] [] ∧
      t.regs.get .rax = 1 ∧ (∀ k, k ≠ .rax → t.regs.get k = s.regs.get k) ∧ t.mem = s.mem := by
  generalize eq : step i495 s = t
  obtain ⟨pc,live,df,mem,value,regs⟩ := code1 h.live eq.symm
  exact ⟨t,h.change pc live df mem (regs _ (by decide)),single ha h i495 (by unfold shortPC;cases e.pr <;> rfl)
    (by unfold shortPC;cases e.pr <;> decide) ⟨rfl,rfl⟩ eq.symm rfl,value,regs,mem⟩


theorem outKept (ha : Admitted e m a) (sec : Secured e s)
    (w : Stored s.mem.read t.mem.read a.out 8 (answer m a)) : Secured e t := by
  apply sec.keep
  intro j hj
  have fit := stackFit (p := frame e+280) (n := 56) ha (by omega) (by omega)
  have ins : Within (frame e+280) 56 (addr (frame e+280+j)) := by
    unfold Within
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by unfold Fits at fit;omega)]
    omega
  exact w.away _ ((space ha).apart _ (stacked ha (by omega) (by omega) _ ins)).2.2

theorem answerFit (m : Lantern.Reference.Memory) (a : Args) : answer m a < 2^64 := by
  unfold answer
  exact (count a.preset m a.state a.epoch).toBitVec.isLt

theorem output (ha : Admitted e m a) (he : Entry m a)
    (h : Ready e (pos e 63) s) {s₀ : Cpu} (c : Calculated e m a s₀ s) :
    ∃ t, Ready e (pos e 67) t ∧ Segment e s t [entry e (pos e 63) i471] [wr a.out 8] ∧
      Stored s.mem.read t.mem.read a.out 8 (answer m a) ∧ t.regs = s.regs := by
  exact storeReg (n := 4) ha h (by unfold pos beginAt;cases e.pr <;> decide) .r13 0 .rax
    (by unfold pos beginAt;cases e.pr <;> rfl) (by rw [c.out];exact BitVec.add_zero _)
    he.outputFit (space ha).out (answerFit m a) c.value

end Lantern.Proofs.X86_64.GetCommitteeCountPerSlot

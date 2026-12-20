import LanternProofs.GetCommitteeCountPerSlot.Result
import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.X86_64.GetCommitteeCountPerSlot.Cycle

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
set_option maxHeartbeats 7000000
attribute [local irreducible] tally total cursor answer

def resultLog (e : Setup) : Log :=
  [entry e (pos e 35) (i443 e.pr),entry e (pos e 39) (i447 e.pr),
    entry e (pos e 44) i452,entry e (pos e 47) i455,entry e (pos e 51) i459,
    entry e (pos e 56) i464,entry e (pos e 59) i467]

theorem exec443 (pr : Preset) (live : s.ms = none) (ht : t = step (i443 pr) s) :
    t.rip = s.rip + addr 4 ∧ t.ms = none ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem ∧ (t.regs.get .rax = (s.regs.get .rax >>> divisorShift pr)) ∧
    ∀ g, g ≠ .rax → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  cases pr
  all_goals simp [X86.step,i443,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval,divisorShift,maximum]
  repeat' apply And.intro
  all_goals first | exact live | rfl | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem exec447 (pr : Preset) (live : s.ms = none) (ht : t = step (i447 pr) s) :
    t.rip = s.rip + addr 5 ∧ t.ms = none ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem ∧ (t.regs.get .rcx = (addr (maximum pr))) ∧
    ∀ g, g ≠ .rcx → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  cases pr
  all_goals simp [X86.step,i447,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval,divisorShift,maximum]
  repeat' apply And.intro
  all_goals first | exact live | rfl | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem exec452  (live : s.ms = none) (ht : t = step i452 s) :
    t.rip = s.rip + addr 3 ∧ t.ms = none ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem ∧ (Cc.eval .ae t.flags = true ↔ (s.regs.get .rcx).toNat ≤ (s.regs.get .rax).toNat) ∧
    t.regs = s.regs := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  simp [X86.step,i452,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval,divisorShift,maximum]
  exact live

theorem exec455  (live : s.ms = none) (ht : t = step i455 s) :
    t.rip = s.rip + addr 4 ∧ t.ms = none ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem ∧ (t.regs.get .rax = (if Cc.eval .ae s.flags then s.regs.get .rcx else s.regs.get .rax)) ∧
    ∀ g, g ≠ .rax → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  cases cc : Cc.eval .ae s.flags
  all_goals simp [X86.step,i455,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,cc,divisorShift,maximum]
  repeat' apply And.intro
  all_goals first | exact live | rfl | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem exec459  (live : s.ms = none) (ht : t = step i459 s) :
    t.rip = s.rip + addr 5 ∧ t.ms = none ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem ∧ (t.regs.get .rcx = (1)) ∧
    ∀ g, g ≠ .rcx → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  simp [X86.step,i459,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval,divisorShift,maximum]
  repeat' apply And.intro
  all_goals first | exact live | rfl | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem exec464  (live : s.ms = none) (ht : t = step i464 s) :
    t.rip = s.rip + addr 3 ∧ t.ms = none ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem ∧ (Cc.eval .e t.flags = true ↔ s.regs.get .rax = 0) ∧
    t.regs = s.regs := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  simp [X86.step,i464,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval,divisorShift,maximum]
  exact live

theorem exec467  (live : s.ms = none) (ht : t = step i467 s) :
    t.rip = s.rip + addr 4 ∧ t.ms = none ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem ∧ (t.regs.get .rax = (if Cc.eval .e s.flags then s.regs.get .rcx else s.regs.get .rax)) ∧
    ∀ g, g ≠ .rax → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  cases cc : Cc.eval .e s.flags
  all_goals simp [X86.step,i467,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,cc,divisorShift,maximum]
  repeat' apply And.intro
  all_goals first | exact live | rfl | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)



theorem finishCount (ha : Admitted e m a) (ok : Completed m a n)
    (h : Ready e (pos e 35) s) (val : s.regs.get .rax = addr n) :
    ∃ t, Ready e (pos e 63) t ∧ Segment e s t (resultLog e) [] ∧ t.mem = s.mem ∧
      t.regs.get .rax = addr (answer m a) ∧ ∀ k, k ≠ .rax → k ≠ .rcx → t.regs.get k = s.regs.get k := by
  let s0 := s
  have h0 : Ready e (pos e 35) s0 := h
  generalize ht0 : step (i443 e.pr) s0 = s1
  obtain ⟨pc0,l0,df0,m0,x0,r0⟩ := exec443 e.pr h0.live ht0.symm
  have p0 := single ha h0 (i443 e.pr) (by unfold pos;cases e.pr <;> rfl)
    (by unfold pos;cases e.pr <;> decide) (by cases e.pr <;> decide) ht0.symm (xs := []) (by cases e.pr <;> rfl)
  have h1 := h0.change (n := 4) pc0 l0 df0 m0 (r0 .rsp (by decide))
  generalize ht1 : step (i447 e.pr) s1 = s2
  obtain ⟨pc1,l1,df1,m1,x1,r1⟩ := exec447 e.pr h1.live ht1.symm
  have p1 := single ha h1 (i447 e.pr) (by unfold pos;cases e.pr <;> rfl)
    (by unfold pos;cases e.pr <;> decide) (by cases e.pr <;> decide) ht1.symm (xs := []) (by cases e.pr <;> rfl)
  have h2 := h1.change (n := 5) pc1 l1 df1 m1 (r1 .rsp (by decide))
  generalize ht2 : step i452 s2 = s3
  obtain ⟨pc2,l2,df2,m2,x2,r2⟩ := exec452 h2.live ht2.symm
  have p2 := single ha h2 i452 (by unfold pos;cases e.pr <;> rfl)
    (by unfold pos;cases e.pr <;> decide) (by cases e.pr <;> decide) ht2.symm (xs := []) (rfl)
  have h3 := h2.change (n := 3) pc2 l2 df2 m2 (by rw [r2])
  generalize ht3 : step i455 s3 = s4
  obtain ⟨pc3,l3,df3,m3,x3,r3⟩ := exec455 h3.live ht3.symm
  have p3 := single ha h3 i455 (by unfold pos;cases e.pr <;> rfl)
    (by unfold pos;cases e.pr <;> decide) (by cases e.pr <;> decide) ht3.symm (xs := []) (rfl)
  have h4 := h3.change (n := 4) pc3 l3 df3 m3 (r3 .rsp (by decide))
  generalize ht4 : step i459 s4 = s5
  obtain ⟨pc4,l4,df4,m4,x4,r4⟩ := exec459 h4.live ht4.symm
  have p4 := single ha h4 i459 (by unfold pos;cases e.pr <;> rfl)
    (by unfold pos;cases e.pr <;> decide) (by cases e.pr <;> decide) ht4.symm (xs := []) (rfl)
  have h5 := h4.change (n := 5) pc4 l4 df4 m4 (r4 .rsp (by decide))
  generalize ht5 : step i464 s5 = s6
  obtain ⟨pc5,l5,df5,m5,x5,r5⟩ := exec464 h5.live ht5.symm
  have p5 := single ha h5 i464 (by unfold pos;cases e.pr <;> rfl)
    (by unfold pos;cases e.pr <;> decide) (by cases e.pr <;> decide) ht5.symm (xs := []) (rfl)
  have h6 := h5.change (n := 3) pc5 l5 df5 m5 (by rw [r5])
  generalize ht6 : step i467 s6 = s7
  obtain ⟨pc6,l6,df6,m6,x6,r6⟩ := exec467 h6.live ht6.symm
  have p6 := single ha h6 i467 (by unfold pos;cases e.pr <;> rfl)
    (by unfold pos;cases e.pr <;> decide) (by cases e.pr <;> decide) ht6.symm (xs := []) (rfl)
  have h7 := h6.change (n := 4) pc6 l6 df6 m6 (r6 .rsp (by decide))

  have down : s2.regs.get .rax = divided a.preset n := by
    rw [r1 _ (by decide),x0,show s0.regs.get .rax = addr n from val,ha.preset];rfl
  rw [ha.preset] at x1
  have cap : s4.regs.get .rax = capped a.preset n := by
    rw [down,x1,maximumNat] at x2
    rw [x3,r2,x1,down]
    unfold capped
    simp only [x2]
    split_ifs <;> first | rfl | omega
  refine ⟨s7,h7,p0.join (p1.join (p2.join (p3.join (p4.join (p5.join p6))))),?_,?_,?_⟩
  · rw [m6,m5,m4,m3,m2,m1,m0]
  · have v := (r4 .rax (by decide)).trans cap
    rw [v] at x5
    rw [x6,r5,x4,v,← capResult ok]
    simp only [x5]
  · intro k ka kc
    rw [r6 k ka,r5,r4 k kc,r3 k ka,r2,r1 k kc,r0 k ka]

end Lantern.Proofs.X86_64.GetCommitteeCountPerSlot

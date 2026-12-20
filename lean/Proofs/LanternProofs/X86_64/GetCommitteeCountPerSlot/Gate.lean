import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.X86_64.GetCommitteeCountPerSlot.Probe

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
theorem exec71 (live : s.ms = none) (ht : t = step i71 s) :
    t.rip = s.rip + addr 3 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧ t.mem = s.mem ∧
    (Cc.eval .e t.flags = true ↔ s.regs.get .r15 = 0) ∧ t.regs = s.regs := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  simp [X86.step,i71,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval,Lantern.X86_64.StateCopySize.mulExact]
  exact live


def testCacheLog (e : Setup) := [entry e 71 i71,entry e 74 i74]
theorem testCache (ha : Admitted e m a) (h : Ready e 71 s)
    (base : Anchor e a s) (flag : Prop) [Decidable flag] (test : s.regs.get .r15 = 0 ↔ flag) :
    ∃ t, Ready e (if flag then 371 else 80) t ∧
      Segment e s t (testCacheLog e) [] ∧ t.mem = s.mem ∧ Anchor e a t := by
  generalize st : step i71 s = b
  obtain ⟨pc,live,df,mem,cond,regs⟩ := exec71 h.live st.symm
  have ready := h.change pc live df mem (by rw [regs])
  have seg := single ha h i71 rfl (by cases e.pr <;> decide) ⟨rfl,rfl⟩ st.symm (xs := []) rfl
  have cmp : Cc.eval .e b.flags = true ↔ flag := by
    exact cond.trans test
  obtain ⟨t,rd,w,same,keep⟩ := jumpCond (n := 6) (j := 371) ha ready .e 291 rfl
    (by cases e.pr <;> decide) (by cases e.pr <;> decide) rfl flag cmp
  exact ⟨t,rd,seg.join w,same.trans mem,by
    constructor <;> rw [keep,regs] <;> first | exact base.sp | exact base.state | exact base.ep | exact base.cache | exact base.out⟩

def testSeedLog (e : Setup) := [entry e 110 i110,entry e 113 i113]
theorem testSeed (ha : Admitted e m a) (h : Ready e 110 s)
    (base : Anchor e a s) (flag : Prop) [Decidable flag] (test : s.regs.get .rax ≠ 0 ↔ flag) :
    ∃ t, Ready e (if flag then 371 else 119) t ∧
      Segment e s t (testSeedLog e) [] ∧ t.mem = s.mem ∧ Anchor e a t := by
  generalize st : step i110 s = b
  obtain ⟨pc,live,df,mem,cond,regs⟩ := exec360 h.live st.symm
  have ready := h.change pc live df mem (by rw [regs])
  have seg := single ha h i110 rfl (by cases e.pr <;> decide) ⟨rfl,rfl⟩ st.symm (xs := []) rfl
  have cmp : Cc.eval .ne b.flags = true ↔ flag := by
    rw [← test,ne_eq,← cond];simp [Cc.eval]
  obtain ⟨t,rd,w,same,keep⟩ := jumpCond (n := 6) (j := 371) ha ready .ne 252 rfl
    (by cases e.pr <;> decide) (by cases e.pr <;> decide) rfl flag cmp
  exact ⟨t,rd,seg.join w,same.trans mem,by
    constructor <;> rw [keep,regs] <;> first | exact base.sp | exact base.state | exact base.ep | exact base.cache | exact base.out⟩

def testKeyLog (e : Setup) := [entry e 135 i135,entry e 138 i138]
theorem testKey (ha : Admitted e m a) (h : Ready e 135 s)
    (base : Anchor e a s) (flag : Prop) [Decidable flag] (test : s.regs.get .rax ≠ 0 ↔ flag) :
    ∃ t, Ready e (if flag then 371 else 144) t ∧
      Segment e s t (testKeyLog e) [] ∧ t.mem = s.mem ∧ Anchor e a t := by
  generalize st : step i135 s = b
  obtain ⟨pc,live,df,mem,cond,regs⟩ := exec360 h.live st.symm
  have ready := h.change pc live df mem (by rw [regs])
  have seg := single ha h i135 rfl (by cases e.pr <;> decide) ⟨rfl,rfl⟩ st.symm (xs := []) rfl
  have cmp : Cc.eval .ne b.flags = true ↔ flag := by
    rw [← test,ne_eq,← cond];simp [Cc.eval]
  obtain ⟨t,rd,w,same,keep⟩ := jumpCond (n := 6) (j := 371) ha ready .ne 227 rfl
    (by cases e.pr <;> decide) (by cases e.pr <;> decide) rfl flag cmp
  exact ⟨t,rd,seg.join w,same.trans mem,by
    constructor <;> rw [keep,regs] <;> first | exact base.sp | exact base.state | exact base.ep | exact base.cache | exact base.out⟩

end Lantern.Proofs.X86_64.GetCommitteeCountPerSlot

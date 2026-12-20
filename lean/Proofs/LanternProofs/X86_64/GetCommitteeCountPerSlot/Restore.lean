import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.X86_64.GetCommitteeCountPerSlot.RestoreOps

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

def restoreLog (e : Setup) (bad : Bool) : Log :=
  [entry e (restorePC e bad 0) i477,
    entry e (restorePC e bad 7) i484,
    entry e (restorePC e bad 9) i486,
    entry e (restorePC e bad 11) i488,
    entry e (restorePC e bad 13) i490,
    entry e (restorePC e bad 15) i492,
    entry e (restorePC e bad 16) i493]

def restoreAccess (e : Setup) :=
  [rd (slot e 0) 8,
    rd (slot e 1) 8,
    rd (slot e 2) 8,
    rd (slot e 3) 8,
    rd (slot e 4) 8,
    rd (slot e 5) 8]

structure Restored (e : Setup) (t : Cpu) : Prop where
  sp : t.regs.get .rsp = e.cpu.regs.get .rsp
  kr15 : t.regs.get .r15 = e.cpu.regs.get .r15
  kr14 : t.regs.get .r14 = e.cpu.regs.get .r14
  kr13 : t.regs.get .r13 = e.cpu.regs.get .r13
  kr12 : t.regs.get .r12 = e.cpu.regs.get .r12
  krbp : t.regs.get .rbp = e.cpu.regs.get .rbp
  krbx : t.regs.get .rbx = e.cpu.regs.get .rbx
  secure : Secured e t

theorem restore (ha : Admitted e m a) (bad : Bool)
    (h0 : Ready e (restorePC e bad 0) s) (sp0 : s.regs.get .rsp = addr (frame e)) (sec0 : Secured e s)
    : ∃ t, Ready e (restorePC e bad 17) t ∧
      Segment e s t (restoreLog e bad) (restoreAccess e) ∧
      t.mem = s.mem ∧ t.regs.get .rax = s.regs.get .rax ∧ Restored e t := by
  obtain ⟨s1,h1,l1,m1,sp1,r1⟩ :=
    releaseFrame ha h0 sp0 (by unfold restorePC shortPC pos beginAt;cases bad <;> cases e.pr <;> rfl) (by unfold restorePC shortPC pos beginAt;cases bad <;> cases e.pr <;> decide)
  have sec1 : Secured e s1 := by unfold Secured;rw [m1];exact sec0
  obtain ⟨s2,h2,l2,m2,sp2,x2,r2⟩ :=
    pop ha h1 .r15 2 (by unfold restorePC shortPC pos beginAt;cases bad <;> cases e.pr <;> rfl)
      (by unfold restorePC shortPC pos beginAt;cases bad <;> cases e.pr <;> decide) (by decide) (j := 0) (by decide) sp1 sec1
  have sec2 : Secured e s2 := by unfold Secured;rw [m2];exact sec1
  obtain ⟨s3,h3,l3,m3,sp3,x3,r3⟩ :=
    pop ha h2 .r14 2 (by unfold restorePC shortPC pos beginAt;cases bad <;> cases e.pr <;> rfl)
      (by unfold restorePC shortPC pos beginAt;cases bad <;> cases e.pr <;> decide) (by decide) (j := 1) (by decide) sp2 sec2
  have sec3 : Secured e s3 := by unfold Secured;rw [m3];exact sec2
  obtain ⟨s4,h4,l4,m4,sp4,x4,r4⟩ :=
    pop ha h3 .r13 2 (by unfold restorePC shortPC pos beginAt;cases bad <;> cases e.pr <;> rfl)
      (by unfold restorePC shortPC pos beginAt;cases bad <;> cases e.pr <;> decide) (by decide) (j := 2) (by decide) sp3 sec3
  have sec4 : Secured e s4 := by unfold Secured;rw [m4];exact sec3
  obtain ⟨s5,h5,l5,m5,sp5,x5,r5⟩ :=
    pop ha h4 .r12 2 (by unfold restorePC shortPC pos beginAt;cases bad <;> cases e.pr <;> rfl)
      (by unfold restorePC shortPC pos beginAt;cases bad <;> cases e.pr <;> decide) (by decide) (j := 3) (by decide) sp4 sec4
  have sec5 : Secured e s5 := by unfold Secured;rw [m5];exact sec4
  obtain ⟨s6,h6,l6,m6,sp6,x6,r6⟩ :=
    pop ha h5 .rbp 1 (by unfold restorePC shortPC pos beginAt;cases bad <;> cases e.pr <;> rfl)
      (by unfold restorePC shortPC pos beginAt;cases bad <;> cases e.pr <;> decide) (by decide) (j := 4) (by decide) sp5 sec5
  have sec6 : Secured e s6 := by unfold Secured;rw [m6];exact sec5
  obtain ⟨s7,h7,l7,m7,sp7,x7,r7⟩ :=
    pop ha h6 .rbx 1 (by unfold restorePC shortPC pos beginAt;cases bad <;> cases e.pr <;> rfl)
      (by unfold restorePC shortPC pos beginAt;cases bad <;> cases e.pr <;> decide) (by decide) (j := 5) (by decide) sp6 sec6
  have sec7 : Secured e s7 := by unfold Secured;rw [m7];exact sec6
  refine ⟨_,h7,((((((l1.join l2).join l3).join l4).join l5).join l6).join l7),?_,?_,⟨sp7.trans (returnTop ha).symm,?_,?_,?_,?_,?_,?_,sec7⟩⟩
  · rw [m7,m6,m5,m4,m3,m2,m1]
  · rw [r7 .rax (by decide) (by decide),r6 .rax (by decide) (by decide),r5 .rax (by decide) (by decide),
      r4 .rax (by decide) (by decide),r3 .rax (by decide) (by decide),r2 .rax (by decide) (by decide),
      r1 .rax (by decide)]
  · rw [r7 .r15 (by decide) (by decide),r6 .r15 (by decide) (by decide),r5 .r15 (by decide) (by decide),
      r4 .r15 (by decide) (by decide),r3 .r15 (by decide) (by decide),x2];rfl
  · rw [r7 .r14 (by decide) (by decide),r6 .r14 (by decide) (by decide),r5 .r14 (by decide) (by decide),
      r4 .r14 (by decide) (by decide),x3];rfl
  · rw [r7 .r13 (by decide) (by decide),r6 .r13 (by decide) (by decide),r5 .r13 (by decide) (by decide),
      x4];rfl
  · rw [r7 .r12 (by decide) (by decide),r6 .r12 (by decide) (by decide),x5];rfl
  · rw [r7 .rbp (by decide) (by decide),x6];rfl
  · rw [x7];rfl

end Lantern.Proofs.X86_64.GetCommitteeCountPerSlot

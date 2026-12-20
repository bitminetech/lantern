import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.X86_64.GetCommitteeCountPerSlot.SaveOps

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

def saveLog (e : Setup) : Log :=
  [entry e 0 i0,
    entry e 1 i1,
    entry e 2 i2,
    entry e 4 i4,
    entry e 6 i6,
    entry e 8 i8,
    entry e 10 i10]

def saveAccess (e : Setup) :=
  [wr (slot e 5) 8,
    wr (slot e 4) 8,
    wr (slot e 3) 8,
    wr (slot e 2) 8,
    wr (slot e 1) 8,
    wr (slot e 0) 8]

theorem saveFrame (ha : Admitted e m a) :
    ∃ t, Ready e 17 t ∧
      Segment e e.cpu t (saveLog e) (saveAccess e) ∧
      Snapshot e m t.mem.read 0 7 ∧ t.regs.get .rsp = addr (frame e) ∧
      ∀ k, k ≠ .rsp → t.regs.get k = e.cpu.regs.get k := by
  have h0 := Ready.initial ha
  have b0 := entrySlot ha
  have sp0 : e.cpu.regs.get .rsp = addr (slot e 6) := returnTop ha
  have keep0 (k : GPR) (_ : k ≠ .rsp) : e.cpu.regs.get k = e.cpu.regs.get k := rfl
  obtain ⟨s1,h1,l1,b1,sp1,r1⟩ :=
    push ha h0 .rbx 1 rfl (by cases e.pr <;> decide) (j := 5) (by decide)
      (keep0 .rbx (by decide)) sp0 b0
  have keep1 (k : GPR) (ne : k ≠ .rsp) := (r1 k ne).trans (keep0 k ne)
  obtain ⟨s2,h2,l2,b2,sp2,r2⟩ :=
    push ha h1 .rbp 1 rfl (by cases e.pr <;> decide) (j := 4) (by decide)
      (keep1 .rbp (by decide)) sp1 b1
  have keep2 (k : GPR) (ne : k ≠ .rsp) := (r2 k ne).trans (keep1 k ne)
  obtain ⟨s3,h3,l3,b3,sp3,r3⟩ :=
    push ha h2 .r12 2 rfl (by cases e.pr <;> decide) (j := 3) (by decide)
      (keep2 .r12 (by decide)) sp2 b2
  have keep3 (k : GPR) (ne : k ≠ .rsp) := (r3 k ne).trans (keep2 k ne)
  obtain ⟨s4,h4,l4,b4,sp4,r4⟩ :=
    push ha h3 .r13 2 rfl (by cases e.pr <;> decide) (j := 2) (by decide)
      (keep3 .r13 (by decide)) sp3 b3
  have keep4 (k : GPR) (ne : k ≠ .rsp) := (r4 k ne).trans (keep3 k ne)
  obtain ⟨s5,h5,l5,b5,sp5,r5⟩ :=
    push ha h4 .r14 2 rfl (by cases e.pr <;> decide) (j := 1) (by decide)
      (keep4 .r14 (by decide)) sp4 b4
  have keep5 (k : GPR) (ne : k ≠ .rsp) := (r5 k ne).trans (keep4 k ne)
  obtain ⟨s6,h6,l6,b6,sp6,r6⟩ :=
    push ha h5 .r15 2 rfl (by cases e.pr <;> decide) (j := 0) (by decide)
      (keep5 .r15 (by decide)) sp5 b5
  have keep6 (k : GPR) (ne : k ≠ .rsp) := (r6 k ne).trans (keep5 k ne)
  obtain ⟨s7,h7,l7,m7,sp7,r7⟩ := allocate ha h6 sp6
  have keep7 (k : GPR) (ne : k ≠ .rsp) := (r7 k ne).trans (keep6 k ne)
  have b7 : Snapshot e m s7.mem.read 0 7 := by rw [m7];exact b6
  exact ⟨_,h7,((((((l1.join l2).join l3).join l4).join l5).join l6).join l7),b7,sp7,keep7⟩

end Lantern.Proofs.X86_64.GetCommitteeCountPerSlot

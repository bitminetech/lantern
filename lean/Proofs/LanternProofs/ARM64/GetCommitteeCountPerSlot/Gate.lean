import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.ARM64.GetCommitteeCountPerSlot.Probe

import LanternProofs.GetCommitteeCountPerSlot.Entries
import LanternProofs.ARM64.ActivationChurn.Witness
import LanternProofs.ARM64.lantern_compute_fork_data_root.Equal

namespace Lantern.Proofs.ARM64.GetCommitteeCountPerSlot

open Arm64 Lantern.Models Lantern.Models.ARM64 Lantern.Contract
open Lantern.Reference
open Lantern.Reference.GetCommitteeCountPerSlot
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot (r get put load movZ regOp retInst event immOp)
open Lantern.ARM64.ForkDataRoot (field store)
open Lantern.Models.ARM64.lantern_get_committee_count_per_slot

set_option maxRecDepth 16000
set_option maxHeartbeats 7000000


open Lantern.ARM64.ForkDataRoot (Stable)
open Lantern.Proofs.ARM64.lantern_app_store_slot (getPutSame getPutOther getNext getPc)
variable {e : Setup} {a : Args} {m : Lantern.Reference.Memory} {s t u : State} {i j p n : Nat}


attribute [local irreducible] count seed answer total stride payload
set_option maxHeartbeats 8000000

set_option linter.unusedSimpArgs false

def testCacheLog (e : Setup) := [ev e (beforeCopy e 10)]
theorem testCache (ha : Admitted e m a) (h : Ready e (beforeCopy e 10) s)
    (base : Anchor e a s) (flag : Prop) [Decidable flag] (test : get s 24 = 0 ↔ flag) :
    ∃ t, Ready e (if flag then startCheck e else (beforeCopy e 11)) t ∧
      Segment e s t (testCacheLog e) ∧ t.mem = s.mem ∧ Anchor e a t := by
  let t := s.setPC (atPC e (if flag then startCheck e else (beforeCopy e 11)))
  have code : inst e ((beforeCopy e 10)) = .cbz .W64 false (r 24) 212 := by
    unfold inst beforeCopy;cases e.pr <;> rfl
  have step : e.env.prog.evalInst (.cbz .W64 false (r 24) 212) s =
      if get s 24 = 0 then s.setPC (s.pc+212) else s.advancePC := by
    simp [Program.evalInst,execInstWithSvc,State.readReg,beq_iff_eq]
  have cpu : e.env.prog.evalInst (.cbz .W64 false (r 24) 212) s = t := by
    rw [step]
    have dest : s.pc + 212 = atPC e (startCheck e) := by
      rw [h.pc];unfold atPC beforeCopy startCheck;rw [BitVec.add_assoc];cases e.pr <;> rfl
    have next : s.pc + 4 = atPC e ((beforeCopy e 11)) := forward h.pc
    unfold t
    by_cases yes : flag
    · rw [ite_eq_left (test.mpr yes),dest,ite_eq_left yes]
    · rw [ite_eq_right (mt test.mp yes),ite_eq_right yes,← next];rfl
  exact ⟨t,⟨rfl,h.running,h.stable⟩,one ha h (by unfold beforeCopy;cases e.pr <;> decide) code rfl rfl cpu
    (Event.mk.injEq .. |>.mpr ⟨h.pc,base.sp,rfl,rfl⟩),rfl,⟨base.sp,base.state,base.ep,base.cache,base.out,base.k18⟩⟩


def testSeedLog (e : Setup) := [ev e (beforeCopy e 19)]
theorem testSeed (ha : Admitted e m a) (h : Ready e (beforeCopy e 19) s)
    (base : Anchor e a s) (flag : Prop) [Decidable flag] (test : get s 0 ≠ 0 ↔ flag) :
    ∃ t, Ready e (if flag then startCheck e else (beforeCopy e 20)) t ∧
      Segment e s t (testSeedLog e) ∧ t.mem = s.mem ∧ Anchor e a t := by
  let t := s.setPC (atPC e (if flag then startCheck e else (beforeCopy e 20)))
  have code : inst e ((beforeCopy e 19)) = .cbz .W64 true (r 0) 176 := by
    unfold inst beforeCopy;cases e.pr <;> rfl
  have step : e.env.prog.evalInst (.cbz .W64 true (r 0) 176) s =
      if get s 0 ≠ 0 then s.setPC (s.pc+176) else s.advancePC := by
    simp [Program.evalInst,execInstWithSvc,State.readReg,beq_iff_eq]
  have cpu : e.env.prog.evalInst (.cbz .W64 true (r 0) 176) s = t := by
    rw [step]
    have dest : s.pc + 176 = atPC e (startCheck e) := by
      rw [h.pc];unfold atPC beforeCopy startCheck;rw [BitVec.add_assoc];cases e.pr <;> rfl
    have next : s.pc + 4 = atPC e ((beforeCopy e 20)) := forward h.pc
    unfold t
    by_cases yes : flag
    · rw [ite_eq_left (test.mpr yes),dest,ite_eq_left yes]
    · rw [ite_eq_right (mt test.mp yes),ite_eq_right yes,← next];rfl
  exact ⟨t,⟨rfl,h.running,h.stable⟩,one ha h (by unfold beforeCopy;cases e.pr <;> decide) code rfl rfl cpu
    (Event.mk.injEq .. |>.mpr ⟨h.pc,base.sp,rfl,rfl⟩),rfl,⟨base.sp,base.state,base.ep,base.cache,base.out,base.k18⟩⟩


def testKeyLog (e : Setup) := [ev e (beforeCopy e 24)]
theorem testKey (ha : Admitted e m a) (h : Ready e (beforeCopy e 24) s)
    (base : Anchor e a s) (flag : Prop) [Decidable flag] (test : get s 0 ≠ 0 ↔ flag) :
    ∃ t, Ready e (if flag then startCheck e else (beforeCopy e 25)) t ∧
      Segment e s t (testKeyLog e) ∧ t.mem = s.mem ∧ Anchor e a t := by
  let t := s.setPC (atPC e (if flag then startCheck e else (beforeCopy e 25)))
  have code : inst e ((beforeCopy e 24)) = .cbz .W64 true (r 0) 156 := by
    unfold inst beforeCopy;cases e.pr <;> rfl
  have step : e.env.prog.evalInst (.cbz .W64 true (r 0) 156) s =
      if get s 0 ≠ 0 then s.setPC (s.pc+156) else s.advancePC := by
    simp [Program.evalInst,execInstWithSvc,State.readReg,beq_iff_eq]
  have cpu : e.env.prog.evalInst (.cbz .W64 true (r 0) 156) s = t := by
    rw [step]
    have dest : s.pc + 156 = atPC e (startCheck e) := by
      rw [h.pc];unfold atPC beforeCopy startCheck;rw [BitVec.add_assoc];cases e.pr <;> rfl
    have next : s.pc + 4 = atPC e ((beforeCopy e 25)) := forward h.pc
    unfold t
    by_cases yes : flag
    · rw [ite_eq_left (test.mpr yes),dest,ite_eq_left yes]
    · rw [ite_eq_right (mt test.mp yes),ite_eq_right yes,← next];rfl
  exact ⟨t,⟨rfl,h.running,h.stable⟩,one ha h (by unfold beforeCopy;cases e.pr <;> decide) code rfl rfl cpu
    (Event.mk.injEq .. |>.mpr ⟨h.pc,base.sp,rfl,rfl⟩),rfl,⟨base.sp,base.state,base.ep,base.cache,base.out,base.k18⟩⟩


end Lantern.Proofs.ARM64.GetCommitteeCountPerSlot

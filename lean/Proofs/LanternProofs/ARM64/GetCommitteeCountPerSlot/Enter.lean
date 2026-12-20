import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.ARM64.GetCommitteeCountPerSlot.SaveOps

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

def saveLog (e : Setup) : List Event :=
  [firstLog e,
    ev e 1,
    ev e 2 (wr (slot e 2) 8 ++ wr (slot e 2+8) 8),
    ev e 3 (wr (slot e 4) 8 ++ wr (slot e 4+8) 8),
    ev e 4 (wr (slot e 6) 8 ++ wr (slot e 6+8) 8),
    ev e 5 (wr (slot e 8) 8 ++ wr (slot e 8+8) 8),
    ev e 6 (wr (slot e 10) 8 ++ wr (slot e 10+8) 8)]

theorem saveFrame (ha : Admitted e m a) :
    ∃ t, Ready e 7 t ∧
      Segment e e.state t (saveLog e) ∧
      Snapshot e m t.mem.read8 0 12 ∧ t.sp = addr (frame e) ∧
      ∀ k, k < 31 → k ≠ 29 → get t k = get e.state k := by
  obtain ⟨s1,h1,l1,b1,sp1,r1⟩ := startFrame ha
  obtain ⟨s2,h2,l2,_,r2,m2,p2⟩ := exec1 ha h1 sp1
  have sp2 := p2.trans sp1
  have b2 : Snapshot e m s2.mem.read8 0 2 := by rw [m2];exact b1
  have keep2 (k : Nat) (hk : k < 31) (ne : k ≠ 29) := (r2 k hk ne).trans (r1 k)
  obtain ⟨s3,h3,l3,b3,sp3,r3⟩ :=
    savePair ha h2 sp2 b2 (by decide) (by cases e.pr <;> decide) 19 20
      (by unfold inst opAt;cases e.pr <;> rfl) (keep2 _ (by decide) (by decide)) (keep2 _ (by decide) (by decide))
  have keep3 (k : Nat) (hk : k < 31) (ne : k ≠ 29) := (r3 k).trans (keep2 k hk ne)
  obtain ⟨s4,h4,l4,b4,sp4,r4⟩ :=
    savePair ha h3 sp3 b3 (by decide) (by cases e.pr <;> decide) 21 22
      (by unfold inst opAt;cases e.pr <;> rfl) (keep3 _ (by decide) (by decide)) (keep3 _ (by decide) (by decide))
  have keep4 (k : Nat) (hk : k < 31) (ne : k ≠ 29) := (r4 k).trans (keep3 k hk ne)
  obtain ⟨s5,h5,l5,b5,sp5,r5⟩ :=
    savePair ha h4 sp4 b4 (by decide) (by cases e.pr <;> decide) 23 24
      (by unfold inst opAt;cases e.pr <;> rfl) (keep4 _ (by decide) (by decide)) (keep4 _ (by decide) (by decide))
  have keep5 (k : Nat) (hk : k < 31) (ne : k ≠ 29) := (r5 k).trans (keep4 k hk ne)
  obtain ⟨s6,h6,l6,b6,sp6,r6⟩ :=
    savePair ha h5 sp5 b5 (by decide) (by cases e.pr <;> decide) 25 26
      (by unfold inst opAt;cases e.pr <;> rfl) (keep5 _ (by decide) (by decide)) (keep5 _ (by decide) (by decide))
  have keep6 (k : Nat) (hk : k < 31) (ne : k ≠ 29) := (r6 k).trans (keep5 k hk ne)
  obtain ⟨s7,h7,l7,b7,sp7,r7⟩ :=
    savePair ha h6 sp6 b6 (by decide) (by cases e.pr <;> decide) 27 28
      (by unfold inst opAt;cases e.pr <;> rfl) (keep6 _ (by decide) (by decide)) (keep6 _ (by decide) (by decide))
  have keep7 (k : Nat) (hk : k < 31) (ne : k ≠ 29) := (r7 k).trans (keep6 k hk ne)
  exact ⟨_,h7,((((((l1.join l2).join l3).join l4).join l5).join l6).join l7),b7,sp7,keep7⟩

end Lantern.Proofs.ARM64.GetCommitteeCountPerSlot

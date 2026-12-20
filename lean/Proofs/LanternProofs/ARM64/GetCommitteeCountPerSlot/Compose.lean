import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.ARM64.GetCommitteeCountPerSlot.MatchLogs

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

variable {d : Setup} {b : Lantern.Reference.Memory} {l k : List Event}
  {s' t' : State}


theorem pairSeedStage (ha : Admitted e m a) (hb : Admitted d b a) (he : Entry m a) (hf : Entry b a)
    (eq : Related e d) (data : Shared m b a)
    (x : SeedEvidence e m a s t l) (y : SeedEvidence d b a s' t' k) :
    Paired e d (seedStage e l) (seedStage d k) := by
  obtain ⟨_,_,vx⟩ := x
  obtain ⟨_,_,vy⟩ := y
  have pair := relatedSeed ha hb he hf eq data vx vy
  have head₁ : seedLog e l = [branchEvent e (seedPC e) e.layout.seed] ++ l := rfl
  have head₂ : seedLog d k = [branchEvent d (seedPC d) d.layout.seed] ++ k := rfl
  unfold seedStage
  rw [head₁,head₂,List.append_assoc (setupSeedLog e),List.append_assoc (setupSeedLog d)]
  exact (eq.same eq.setupSeedLogEq).append
    (((eq.same eq.seedHead).append pair).append (eq.same eq.testSeedLogEq))

theorem pairKeyStage (ha : Admitted e m a) (hb : Admitted d b a) (he : Entry m a) (hf : Entry b a)
    (eq : Related e d) (data : Shared m b a)
    (x : KeyEvidence e m a s t l) (y : KeyEvidence d b a s' t' k) :
    Paired e d (keyStage e l) (keyStage d k) := by
  obtain ⟨_,_,vx⟩ := x
  obtain ⟨_,_,vy⟩ := y
  have pair := relatedKey ha hb he hf eq data vx vy
  have head₁ : keyLog e l = [branchEvent e (keyPC e) e.layout.key] ++ l := rfl
  have head₂ : keyLog d k = [branchEvent d (keyPC d) d.layout.key] ++ k := rfl
  unfold keyStage
  rw [head₁,head₂,List.append_assoc (setupKeyLog e),List.append_assoc (setupKeyLog d)]
  have ih := eq.same pair
  exact (eq.same eq.setupKeyLogEq).append
    (((eq.same eq.keyHead).append ih).append (eq.same eq.testKeyLogEq))

theorem pairFindStage (ha : Admitted e m a) (hb : Admitted d b a) (he : Entry m a) (hf : Entry b a)
    (eq : Related e d) (data : Shared m b a) (present : a.cache ≠ 0)
    (x : FindEvidence e m a s t i l) (y : FindEvidence d b a s' t' j k) :
    i = j ∧ Paired e d (findStage e a l) (findStage d a k) := by
  obtain ⟨_,_,vx,hx⟩ := x
  obtain ⟨_,_,vy,hy⟩ := y
  obtain ⟨pair,idx⟩ := relatedFind ha hb he hf eq data present vx vy
  refine ⟨hx.trans (idx.trans hy.symm),?_⟩
  have head₁ : findLog e l = [branchEvent e (findPC e) e.layout.find] ++ l := rfl
  have head₂ : findLog d k = [branchEvent d (findPC d) d.layout.find] ++ k := rfl
  unfold findStage
  rw [head₁,head₂]
  have ih := eq.same pair
  exact (eq.same (eq.probeLogEq a)).append ((eq.same eq.findHead).append ih)

end Lantern.Proofs.ARM64.GetCommitteeCountPerSlot

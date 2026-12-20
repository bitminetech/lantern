import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.ARM64.GetCommitteeCountPerSlot.ChildSafe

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

theorem safeBranch (ha : Admitted e m a) (i : Nat) (dest : BitVec 64)
    (known : dest = e.layout.seed ∨ dest = e.layout.key ∨ dest = e.layout.find)
    {l : List Event} (body : Safe e a l) :
    Safe e a (branchEvent e i dest :: l) := by
  suffices Safe e a [branchEvent e i dest] from this.join body
  apply localSafe
  · intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    subst x;exact depthFrame ha
  · simp [All,branchEvent]
  · intro c hc
    have eq : c = e.env.calleeName dest := List.mem_singleton.mp hc
    rw [eq]
    apply named
    tauto

theorem SeedEvidence.safe (ha : Admitted e m a) (he : Entry m a)
    {l : List Event} (h : SeedEvidence e m a s t l) :
    Safe e a (seedStage e l) := by
  obtain ⟨d,f,visit⟩ := h
  have edge : Safe e a (seedLog e l) :=
    safeBranch ha (seedPC e) _ (.inl rfl) (visit.receipt.safe ha)
  exact ((safeSetupSeed ha he).join edge).join (safeTestSeed ha he)

theorem KeyEvidence.safe (ha : Admitted e m a) (he : Entry m a)
    {l : List Event} (h : KeyEvidence e m a s t l) :
    Safe e a (keyStage e l) := by
  obtain ⟨d,f,visit⟩ := h
  have edge : Safe e a (keyLog e l) :=
    safeBranch ha (keyPC e) _ (.inr (.inl rfl)) (visit.receipt.safe ha he)
  exact ((safeSetupKey ha he).join edge).join (safeTestKey ha he)

theorem FindEvidence.safe (ha : Admitted e m a) (he : Entry m a) (hc : Cache m a)
    {l : List Event} (h : FindEvidence e m a s t i l) :
    Safe e a (findStage e a l) := by
  obtain ⟨d,f,visit,_⟩ := h
  have edge : Safe e a (findLog e l) :=
    safeBranch ha (findPC e) _ (.inr (.inr rfl)) (visit.receipt.safe ha hc)
  exact (safeProbe ha he hc).join edge

end Lantern.Proofs.ARM64.GetCommitteeCountPerSlot

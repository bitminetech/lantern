import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.ARM64.GetCommitteeCountPerSlot.Lift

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

theorem named (e : Setup) (p : Lantern.Reference.Address)
    (known : p = e.layout.seed ∨ p = e.layout.key ∨ p = e.layout.find ∨
      p = e.layout.mix ∨ p = e.layout.short ∨ p = e.layout.crypto .arm64) :
    e.env.calleeName p ∈ spec.callees := by
  change e.layout.names .arm64 p ∈ _
  unfold Layout.names
  split_ifs <;> first | decide | tauto

theorem SeedReceipt.safe (ha : Admitted e m a)
    {l : List Event} (h : SeedReceipt e a s t l) : Safe e a l := by
  have g := h.guarantees
  refine liftSafety ha (seedEnv e.layout e.pr s).toEnv _ h.child.sp
    (by change 640 ≤ 640;decide) ?_ (seedAccess a (area e) s.mem.read8) ?_ ?_ ?_ ?_
  · exact fun _ hp => hp
  · exact g.reads
  · exact g.writes
  · exact g.stack
  · intro c hc'
    have hmem : c ∈ GetSeed.spec.callees := g.calls c hc'
    simp only [GetSeed.spec,List.mem_cons,List.not_mem_nil,or_false] at hmem
    rcases hmem with rfl|rfl|rfl <;> decide

theorem KeyReceipt.safe (ha : Admitted e m a) (he : Entry m a)
    {l : List Event} (h : KeyReceipt e m a s t l) : Safe e a l := by
  have g := h.guarantees
  refine liftSafety ha (keyEnv e.layout e.pr s) _ h.child.sp
    (by change 0 ≤ 640;decide) ?_ (keyAccess he (area e)) ?_ ?_ ?_ ?_
  · exact (keyExtent ha).2
  · exact g.reads
  · exact g.writes
  · exact Nat.le_trans g.stack (by change 0 ≤ 640;decide)
  · intro c hc'
    have hmem : c ∈ ([] : List String) := g.calls c hc'
    exact (List.not_mem_nil hmem).elim

theorem FindReceipt.safe (ha : Admitted e m a) (hc : Cache m a)
    {l : List Event} (h : FindReceipt e a s t l) : Safe e a l := by
  have g := h.guarantees
  refine liftSafety ha (findEnv e.layout s) _ h.child.sp
    (by change 0 ≤ 640;decide) ?_ (findAccess hc (area e)) ?_ ?_ ?_ ?_
  · exact (findExtent ha).2
  · exact g.reads
  · exact g.writes
  · exact Nat.le_trans g.stack (by change 0 ≤ 640;decide)
  · intro c hc'
    have hmem : c ∈ ([] : List String) := g.calls c hc'
    exact (List.not_mem_nil hmem).elim

end Lantern.Proofs.ARM64.GetCommitteeCountPerSlot

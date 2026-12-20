import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.ARM64.GetCommitteeCountPerSlot.Bounds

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

theorem preserved (ha : Admitted e m a) (he : Entry m a)
    {b : Lantern.Reference.Memory} (h : After (stack e.env) a m b)
    (x : Lantern.Reference.Address) (hx : Within a.cache a.cacheBytes x) : b x = m x := by
  have apart := he.outC
  apply h.same
  · exact fun hs => ((space ha).apart _ hs).2.1 (.inr (.inr (.inr hx)))
  · unfold Apart at apart
    unfold Within at *
    omega

attribute [local irreducible] result required

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a he adm
  change Setup at e
  change Entry m a at he
  have ha : Admitted e m a := adm
  obtain ⟨f,l,run,evs,rt,res,fr⟩ := executed ha he
  have ok := evs.safe ha he
  have cost := evs.cost ha he
  refine ⟨⟨f,Contract.project e.env f l,l,run,rfl⟩,?_⟩
  intro g out ex
  change State at g
  obtain ⟨ys,other,rfl⟩ := ex
  obtain ⟨rfl,rfl⟩ := DWalk.unique other run
  refine ⟨{
    result := ?_
    writes := fun q hq => .inl (ok.access true q hq)
    reads := fun q hq => Or.imp id Or.inl (ok.access false q hq)
    unchanged := fun q nw _ ns => fr.same q ns nw
    rollback := fun _ q hq => preserved ha he fr q hq
    noFailedEffects := fun _ => rfl
    calls := ok.names
    stack := ?_
    steps := cost
    effects := rfl },rt⟩
  · dsimp only [spec,Contract.project]
    rw [show (g.readReg64 (argReg 0)).toNat = (get g 0).toNat from rfl]
    with_reducible exact res
  · exact stackUse_le_of_all e.env _ 976 ok.low

end Lantern.Proofs.ARM64.GetCommitteeCountPerSlot

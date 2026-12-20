import LanternProofs.ARM64.StorePrune.Execution

namespace Lantern.Proofs.ARM64.StorePrune

open Arm64 Lantern.Models Lantern.Models.ARM64 Lantern.Contract
open Lantern.Reference
open Lantern.Reference.StorePrune
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot (r get put load movZ regOp retInst event immOp)
open Lantern.ARM64.ForkDataRoot (field store)
open Lantern.Models.ARM64.lantern_store_prune

set_option maxRecDepth 16000
set_option maxHeartbeats 7000000



open Lantern.ARM64.ForkDataRoot (Stable)
open Lantern.Proofs.ARM64.lantern_app_store_slot (getPutSame getPutOther getNext getPc)
open Lantern.Reference.GetCommitteeCountPerSlot (Stored sameRead Before)
theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a he adm
  change Setup at e
  change Entry m a at he
  have ha : Admitted e m a := adm
  obtain ⟨f,run,ok,cost,rt,res,fr,undo⟩ := executed ha he
  generalize logEq : events e m a = l at run ok cost
  refine ⟨⟨f,Contract.project e.env f l,l,run,rfl⟩,?_⟩
  intro g out ex
  change State at g
  obtain ⟨ys,other,rfl⟩ := ex
  obtain ⟨rfl,hl⟩ := DWalk.unique other run
  rw [hl]
  refine ⟨{
    result := ?_
    writes := fun q hq => .inl (ok.access true q hq)
    reads := fun q hq => Or.imp id Or.inl (ok.access false q hq)
    unchanged := fun q nw _ ns => fr q nw ns
    rollback := fun fail q hq => undo fail q (.inl hq)
    noFailedEffects := fun _ => rfl
    calls := ok.names
    stack := ?_
    steps := cost
    effects := rfl },rt⟩
  · dsimp only [spec,Contract.project]
    rw [show (g.readReg64 (argReg 0)).toNat = (get g 0).toNat from rfl]
    with_reducible exact res
  · exact stackUse_le_of_all e.env _ 96 ok.low

end Lantern.Proofs.ARM64.StorePrune

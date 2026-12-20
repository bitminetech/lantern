import LanternProofs.X86_64.StorePrune.Execution

namespace Lantern.Proofs.X86_64.StorePrune

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.StorePrune
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000



open lantern_get_seed (fnAccessList fnAccessOf span_iff)
open Lantern.Reference.GetCommitteeCountPerSlot (Stored sameRead Before)
theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a he adm
  change Setup at e
  change Entry m a at he
  have ha : Admitted e m a := adm
  obtain ⟨f,run,cl,ok,_,cost,rt,res,fr,undo⟩ := executed ha he
  generalize logEq : events e m a = l at run cl ok cost
  refine ⟨⟨f,lantern_get_seed.fnProject e.env f l,l,run,cl,rfl⟩,?_⟩
  intro g out ex
  change Cpu at g
  obtain ⟨ys,other,closed,rfl⟩ := ex
  obtain ⟨rfl,hl⟩ := closes_unique other closed run cl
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
  · dsimp only [spec,lantern_get_seed.fnProject]
    with_reducible exact res
  · exact stackUse_le_of_all e.env _ 96 ok.low

end Lantern.Proofs.X86_64.StorePrune

import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.X86_64.GetCommitteeCountPerSlot.Bounds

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

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a he adm
  change Setup at e
  change Entry m a at he
  have ha : Admitted e m a := adm
  obtain ⟨f,l,run,cl,evs,rt,res,fr⟩ := executed ha he
  have ok := evs.safe ha he
  have cost := evs.cost ha he
  refine ⟨⟨f,lantern_get_seed.fnProject e.env f l,l,run,cl,rfl⟩,?_⟩
  intro g out ex
  change Cpu at g
  obtain ⟨ys,other,closed,rfl⟩ := ex
  obtain ⟨rfl,rfl⟩ := closes_unique other closed run cl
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
  · dsimp only [spec,lantern_get_seed.fnProject]
    with_reducible exact res
  · exact stackUse_le_of_all e.env _ 1072 ok.low

end Lantern.Proofs.X86_64.GetCommitteeCountPerSlot

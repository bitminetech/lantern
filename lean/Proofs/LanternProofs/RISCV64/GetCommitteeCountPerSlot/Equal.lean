import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.RISCV64.GetCommitteeCountPerSlot.Bounds


noncomputable section
namespace Lantern.Proofs.RISCV64.GetCommitteeCountPerSlot

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Reference.GetCommitteeCountPerSlot
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)

open Lantern.RISCV64.lantern_get_seed (isRetInst)
variable {e : Setup} {a : Args} {m : Lantern.Reference.Memory}
  {s t r : CPU} {u v w : SailMachine} {i j p n : Nat}


attribute [local irreducible] count seed answer total stride payload
set_option maxHeartbeats 8000000

theorem distinctMix (ha : Admitted e m a) : e.layout.mix ≠ e.layout.short := by
  have fit := ha.layout.fit
  obtain ⟨_,first,_,_,_,_,_⟩ := ha.layout
  have eq := Layout.atNat fit (by omega : e.layout.shortOffset < e.layout.size)
  intro same
  have ne : e.layout.base.toNat = (e.layout.atOffset e.layout.shortOffset).toNat :=
    congrArg BitVec.toNat same
  omega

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

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a he adm
  change Setup at e
  change Entry m a at he
  have ha : Admitted e m a := adm
  obtain ⟨f,l,run,evs,rt,res,fr⟩ := executed ha he
  have ok := evs.safe ha he
  have cost := evs.cost ha he
  refine ⟨⟨f,Contract.project e.env f.cpu l,l,run,rfl⟩,?_⟩
  intro g out ex
  change Final at g
  obtain ⟨ys,other,rfl⟩ := ex

  obtain ⟨z1,z2,rfl⟩ := Walk.unique (distinctMix ha) run other
  have same : g = f := by cases g;cases f;exact congr (congrArg Final.mk z1.symm) z2.symm
  subst g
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
    with_reducible exact res
  · exact stackUse_le_of_all e.env _ 1072 ok.low

end Lantern.Proofs.RISCV64.GetCommitteeCountPerSlot

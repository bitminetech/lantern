import LanternProofs.RISCV64.StorePrune.Execution

noncomputable section
namespace Lantern.Proofs.RISCV64.StorePrune

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Reference.StorePrune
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
open Lantern.Reference.GetCommitteeCountPerSlot (Before Stored sameRead)
theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a he adm
  change Setup at e
  change Entry m a at he
  have ha : Admitted e m a := adm
  obtain ⟨f,run,ok,cost,rt,res,fr,undo⟩ := executed ha he
  generalize logEq : events e m a = l at run ok cost
  refine ⟨⟨f,Contract.project e.env f.cpu l,l,run,rfl⟩,?_⟩
  intro g out ex
  change Final at g
  obtain ⟨ys,other,rfl⟩ := ex

  obtain ⟨z1,z2,hl⟩ := Walk.unique run other
  have same : g = f := by cases g;cases f;exact congr (congrArg Final.mk z1.symm) z2.symm
  subst g
  rw [← hl]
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
    with_reducible exact res
  · exact stackUse_le_of_all e.env _ 96 ok.low

end Lantern.Proofs.RISCV64.StorePrune

import LanternProofs.RISCV64.ChurnUpdate.Valid
noncomputable section
set_option maxRecDepth 262144

namespace Lantern.Proofs.RISCV64.ActivationChurn

open Lantern.Proofs.RISCV64.BalanceChurn (SailDWalk)
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models
open Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Contract
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

open Lantern.Reference.ActivationChurn

variable {k : Kind} {e d : Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : CPU} {u w z : SailMachine}

set_option linter.constructorNameAsVariable false in
theorem evaluateBoard (h : Layout k e a l) (v : Valid k e m a) (ent : Entry k m a) :
    ∃ z f tr, SailDWalk e.canRead 0 e.sail e.cpu z f tr ∧ ScalarBoard z ∧ Returned e ⟨z,f⟩ ∧
      Observed k e m a l tr ∧ (spec k).Guarantees .riscv64 stepBound (stack e) m a (project e f tr) := by
  obtain ⟨_,_,pre⟩ := beginCall h v
  obtain ⟨_,_,xs,inv⟩ := invoke h v ent pre
  obtain ⟨z,f,walk,ret,board,post⟩ := afterCall h v ent inv.post inv.ready
  obtain ⟨rd,wr⟩ := visibleTrace v inv
  have cl := callTrace h inv
  have obs : Observed k e m a l (trace k e m a l xs) := by
    refine ⟨?_,rd,wr,cl⟩
    simp only [trace,List.map_append,inv.pcs,control]
  exact ⟨z,f,trace k e m a l xs,inv.lift walk,board,ret,obs,checkedRun h v ent obs post
    (stackTrace inv) (stepsTrace inv)⟩

end Lantern.Proofs.RISCV64.ActivationChurn
end

noncomputable section
set_option maxRecDepth 262144

namespace Lantern.Proofs.RISCV64.BalanceChurn

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models
open Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Contract
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

open Lantern.Reference.BalanceChurn

variable {k : Kind} {e d viewer : Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : CPU} {u w z : SailMachine}

set_option linter.constructorNameAsVariable false in
theorem evaluateBoard (h : Layout k e a l) (v : Valid k e m a) (ent : Entry k m a) :
    ∃ z f tr, SailDWalk e.canRead 0 e.sail e.cpu z f tr ∧ ScalarBoard z ∧ Returned e ⟨z,f⟩ ∧
      Observed k e m a l tr ∧ (spec k).Guarantees .riscv64 stepBound (stack e) m a (project e f tr) := by
  obtain ⟨z,f,tr,walk,ret,board,post,pcs,rd,wr,cl,stack,len⟩ := evalIn (viewer := e) (fun _ st => st) h v ent
  have obs : Observed k e m a l tr := ⟨pcs,rd,wr,cl⟩
  exact ⟨z,f,tr,walk,board,ret,obs,checkedRun h v ent obs post stack len⟩

end Lantern.Proofs.RISCV64.BalanceChurn
end

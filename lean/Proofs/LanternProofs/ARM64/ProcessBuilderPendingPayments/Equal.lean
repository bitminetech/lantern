import LanternProofs.BuilderPaymentsSchedule
import LanternProofs.ARM64.ProcessBuilderPendingPayments.Run

namespace Lantern.Proofs.ARM64.ProcessBuilderPendingPayments

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.ProcessBuilderPendingPayments
open Lantern.Proofs.ProcessBuilderPendingPayments
open Lantern.Proofs.ARM64.lantern_get_total_active_balance (mkEvent)
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep conditionLo subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3800000
set_option maxRecDepth 16000

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p k n : Nat}

open Lantern.ARM64.ForkDataRoot (Stable platform store)
open Lantern.Reference.ForkDataRoot (Wrote)
open Lantern.ARM64


def machine : Machine Args where
  Env := Contract.Env
  Final := State
  admissible := admitted
  stack := stack
  exec := Exec
  returned := Returned
  samePublic := SamePublic

attribute [local irreducible] trace

def stepBound (_m : Lantern.Reference.Memory) (a : Args) := 14*(6*a.validators+41*slots a+12)+1

set_option linter.constructorNameAsVariable false in
theorem rolled {b : Reference.Memory} {st : Nat} (res : Result m a st b)
    (bad : st ≠ 0) : ∀ q, Within a.state a.extent q → b q = m q := by
  unfold Result at res
  split at res
  · exact (bad res.1).elim
  · exact fun q _ => congrFun res.2 q

set_option maxHeartbeats 4500000 in
set_option linter.constructorNameAsVariable false in
theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a he adm
  change Entry m a at he
  have ha : admitted e m a := adm
  obtain ⟨last,path,sched⟩ := scheduleExists a
  obtain ⟨f,w,rt,res,fr⟩ := run ha he sched
  have ok := safe ha he sched
  refine ⟨⟨f,Contract.project e f (trace e a last path),trace e a last path,w,rfl⟩,?_⟩
  intro g r ex
  change State at g
  obtain ⟨xs,walk,rfl⟩ := ex
  obtain ⟨rfl,rfl⟩ := DWalk.unique walk w
  refine ⟨?_,rt⟩
  refine {
    result := ?_
    writes := fun p hp => .inl (ok.access true p hp)
    reads := ?_
    unchanged := fun p nw _ _ => fr p nw
    rollback := ?_
    noFailedEffects := fun _ => rfl
    calls := ok.names
    stack := ?_
    steps := length e sched
    effects := rfl }
  · dsimp only [spec,Contract.project]
    rw [show (g.readReg64 (argReg 0)).toNat = (get g 0).toNat from rfl]
    with_reducible exact res
  · intro p hp
    exact Or.imp id Or.inl (ok.access false p hp)
  · dsimp only [spec,Contract.project]
    rw [show (g.readReg64 (argReg 0)).toNat = (get g 0).toNat from rfl]
    with_reducible exact rolled (m:=m) (a:=a) (st:=(get g 0).toNat) (b:=(show State from g).mem.read8) res
  · exact Nat.le_trans (stackUse_le_of_all e (trace e a last path) 0 ok.low) (Nat.le_refl _)




end Lantern.Proofs.ARM64.ProcessBuilderPendingPayments

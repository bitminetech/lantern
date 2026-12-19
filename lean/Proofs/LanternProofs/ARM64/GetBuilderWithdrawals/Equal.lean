import LanternProofs.GetBuilderWithdrawals
import LanternProofs.ARM64.GetBuilderWithdrawals.Run

namespace Lantern.Proofs.ARM64.GetBuilderWithdrawals

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.GetBuilderWithdrawals
open Lantern.Proofs.GetBuilderWithdrawals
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

def stepBound (_m : Lantern.Reference.Memory) (a : Args) := 40+20*count a

set_option linter.constructorNameAsVariable false in
theorem rolled {b : Reference.Memory} {st : Nat} (res : Result m a st b)
    (bad : st ≠ 0) : ∀ q, Writable a q → b q = m q := by
  have no : ¬good a := by
    intro ok
    exact bad (res.status.trans (by rw [mark,ite_eq_left ok.1,ite_eq_left ok.2];rfl))
  have same := res.data
  rw [ite_eq_right no] at same
  exact fun q _ => congrFun same q

set_option maxHeartbeats 4500000 in
set_option linter.constructorNameAsVariable false in
theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a he adm
  change Entry m a at he
  have ha : admitted e m a := adm
  obtain ⟨f,w,rt,res,fr⟩ := run ha he
  have ok := safe ha he
  refine ⟨⟨f,Contract.project e f (trace e m a),trace e m a,w,rfl⟩,?_⟩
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
    steps := length e m a
    effects := rfl }
  · dsimp only [spec,Contract.project]
    rw [show (g.readReg64 (argReg 0)).toNat = (get g 0).toNat from rfl]
    with_reducible exact res
  · intro p hp
    exact Or.imp id Or.inl (ok.access false p hp)
  · dsimp only [spec,Contract.project]
    rw [show (g.readReg64 (argReg 0)).toNat = (get g 0).toNat from rfl]
    exact fun _ _ h => h.elim
  · exact Nat.le_trans (stackUse_le_of_all e (trace e m a) 0 ok.low) (Nat.le_refl _)




end Lantern.Proofs.ARM64.GetBuilderWithdrawals

import LanternProofs.GetBuilderWithdrawals
import LanternProofs.X86_64.GetBuilderWithdrawals.Run

namespace Lantern.Proofs.X86_64.GetBuilderWithdrawals

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetBuilderWithdrawals
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.GetBuilderWithdrawals
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


def machine : Machine Args where
  Env := Contract.Env
  Final := Cpu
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
theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a he adm
  change Entry m a at he
  have ha : admitted e m a := adm
  obtain ⟨f,run,cl,rt,res,fr,ok,_,_⟩ := run ha he
  refine ⟨⟨f,Contract.project e f (trace e m a),trace e m a,run,cl,rfl⟩,?_⟩
  intro g out ex
  change Cpu at g
  obtain ⟨ys,other,closed,rfl⟩ := ex
  obtain ⟨rfl,rfl⟩ := closes_unique other closed run cl
  refine ⟨{
    result := ?_
    writes := fun q hq => .inl (ok.access true q hq)
    reads := fun q hq => Or.imp id Or.inl (ok.access false q hq)
    unchanged := fun q nw _ _ => fr q nw
    rollback := ?_
    noFailedEffects := fun _ => rfl
    calls := ok.names
    stack := ?_
    steps := length e m a
    effects := rfl },rt⟩
  · with_reducible
      simp only [spec,Contract.project]
      exact res
  · dsimp only [spec,Contract.project]
    exact fun _ _ h => h.elim
  · have hb := stackUse_le_of_all e (obs e.cpu (trace e m a)) 8 ok.low
    dsimp only [spec,Contract.project]
    exact Nat.le_trans hb (Nat.le_refl _)




end Lantern.Proofs.X86_64.GetBuilderWithdrawals

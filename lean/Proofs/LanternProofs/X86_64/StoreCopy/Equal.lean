import LanternProofs.StoreResizeSchedule
import LanternProofs.X86_64.StoreCopy.Run

namespace Lantern.Proofs.X86_64.StoreCopy

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.StoreCopy
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.StoreCopy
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

def stepBound (_m : Lantern.Reference.Memory) (a : Args) := 16*(tapeBound a)+1

set_option maxHeartbeats 4500000 in
set_option linter.constructorNameAsVariable false in
theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a he adm
  change Entry m a at he
  have ha : admitted e m a := adm
  obtain ⟨last,path,sched⟩ := scheduleExists 1 he
  obtain ⟨f,run,cl,rt,res,fr,ok,_,_⟩ := run ha he sched
  refine ⟨⟨f,Contract.project e f (trace e a last path),trace e a last path,run,cl,rfl⟩,?_⟩
  intro g out ex
  change Cpu at g
  obtain ⟨ys,other,closed,rfl⟩ := ex
  obtain ⟨rfl,rfl⟩ := closes_unique other closed run cl
  refine ⟨{
    result := ?_
    writes := fun q hq => .inl (ok.access true q hq)
    reads := fun q hq => Or.imp id Or.inl (ok.access false q hq)
    unchanged := fun q nw _ _ => fr q nw
    rollback := fun _ _ h => False.elim h
    noFailedEffects := fun _ => rfl
    calls := ok.names
    stack := ?_
    steps := length e sched
    effects := rfl },rt⟩
  · with_reducible
      simp only [spec,Contract.project]
      exact res
  · have hb := stackUse_le_of_all e (obs e.cpu (trace e a last path)) 8 ok.low
    dsimp only [spec,Contract.project]
    exact Nat.le_trans hb (Nat.le_refl _)




end Lantern.Proofs.X86_64.StoreCopy

import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.X86_64.GetCommitteeCountPerSlot.Local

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

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

theorem All.concat {β : Type} (xs : List β) (log : β → List DataAccess)
    (each : ∀ x ∈ xs, All e a (log x)) : All e a (xs.flatMap log) := by
  induction xs with
  | nil => simp [All]
  | cons x xs ih =>
    rw [List.flatMap_cons]
    exact All.app (each x (by simp)) (ih fun y hy => each y (List.mem_cons_of_mem _ hy))

theorem safeLap (ha : Admitted e m a) (he : Entry m a) (sc : Scanning m a i) :
    All e a (lapAccess (lap m a i)) := by
  unfold lapAccess;split_ifs <;> simp only [lap,Lap.ptr,rd,wr,List.append_assoc,List.cons_append,List.nil_append,
    All,List.forall_mem_cons,List.forall_mem_nil,and_true]
  all_goals repeat' with_reducible apply And.intro
  all_goals first
    | exact fun _ h => False.elim (List.not_mem_nil h)
    | with_reducible exact lapPerm he sc.index 104 (by decide)
    | with_reducible exact lapPerm he sc.index 112 (by decide)

theorem safeRoute (ha : Admitted e m a) (he : Entry m a) (le : low a.preset ≤ total m a) :
    All e a ((route m a 0).flatMap (lapAccess)) :=
  All.concat _ _ (route_prop (P := fun x => All e a (lapAccess x)) (beginScan le)
    (fun _ sc => safeLap ha he sc))

theorem safeFallback (ha : Admitted e m a) (he : Entry m a) : All e a (fallbackAccess m a) := by
  unfold fallbackAccess
  apply All.app
  · simp only [fallbackAccess,rd,wr,List.append_assoc,List.cons_append,List.nil_append,
      All,List.forall_mem_cons,List.forall_mem_nil,and_true]
    repeat' with_reducible apply And.intro
    all_goals first
      | exact fun _ h => False.elim (List.not_mem_nil h)

      | with_reducible exact inputPerm (countInput he)

  split
  · simp [All]
  rename_i ge
  apply All.app
  · simp only [fallbackAccess,rd,wr,List.append_assoc,List.cons_append,List.nil_append,
      All,List.forall_mem_cons,List.forall_mem_nil,and_true]
    repeat' with_reducible apply And.intro
    all_goals first
      | exact fun _ h => False.elim (List.not_mem_nil h)

      | with_reducible exact inputPerm (baseInput he)
      | with_reducible exact inputPerm (epochInput he)

  · exact All.app (safeRoute ha he (Nat.le_of_not_lt ge)) (by simp [All])

theorem safeLookup (ha : Admitted e m a) (he : Entry m a) {b : Lantern.Reference.Memory} (pick : Selection m b a (area e) i) :
    All e a (lookupAccess e m a i) := by
  unfold lookupAccess
  refine All.app (safeSelect ha he) ?_
  split
  · exact safeFallback ha he
  rename_i hit
  simp only [lookupAccess,rd,wr,List.append_assoc,List.cons_append,List.nil_append,
    All,List.forall_mem_cons,List.forall_mem_nil,and_true]
  repeat' with_reducible apply And.intro
  all_goals first
    | exact fun _ h => False.elim (List.not_mem_nil h)
    | with_reducible exact inputPerm (pick.input hit)


end Lantern.Proofs.X86_64.GetCommitteeCountPerSlot

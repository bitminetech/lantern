import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.ARM64.GetCommitteeCountPerSlot.Local

import LanternProofs.GetCommitteeCountPerSlot.Entries
import LanternProofs.ARM64.ActivationChurn.Witness
import LanternProofs.ARM64.lantern_compute_fork_data_root.Equal

namespace Lantern.Proofs.ARM64.GetCommitteeCountPerSlot

open Arm64 Lantern.Models Lantern.Models.ARM64 Lantern.Contract
open Lantern.Reference
open Lantern.Reference.GetCommitteeCountPerSlot
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot (r get put load movZ regOp retInst event immOp)
open Lantern.ARM64.ForkDataRoot (field store)
open Lantern.Models.ARM64.lantern_get_committee_count_per_slot

set_option maxRecDepth 16000
set_option maxHeartbeats 7000000

open Lantern.ARM64.ForkDataRoot (Stable)
open Lantern.Proofs.ARM64.lantern_app_store_slot (getPutSame getPutOther getNext getPc)
variable {e : Setup} {a : Args} {m : Lantern.Reference.Memory} {s t u : State} {i j p n : Nat}

attribute [local irreducible] count seed answer total stride payload
set_option maxHeartbeats 8000000

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

theorem Safe.concat {β : Type} (xs : List β) (log : β → List Event)
    (each : ∀ x ∈ xs, Safe e a (log x)) : Safe e a (xs.flatMap log) := by
  induction xs with
  | nil => apply localSafe <;> simp [All,calls]
  | cons x xs ih =>
    rw [List.flatMap_cons]
    exact Safe.join (each x (by simp)) (ih fun y hy => each y (List.mem_cons_of_mem _ hy))

theorem safeLap (ha : Admitted e m a) (he : Entry m a) (sc : Scanning m a i) :
    Safe e a (lapLog e (lap m a i)) := by
  unfold lapLog;split_ifs <;> apply localSafe
  all_goals simp only [lap,Lap.ptr,ev,rd,wr,calls,All,List.flatMap_cons,List.flatMap_nil,
    List.filterMap_cons,List.filterMap_nil,Option.map_none,List.cons_append,List.nil_append,
    List.forall_mem_cons,List.forall_mem_nil,and_true]
  all_goals repeat' with_reducible apply And.intro
  all_goals first
    | exact fun _ h => False.elim (List.not_mem_nil h)
    | (unfold depth;with_reducible exact depthFrame ha)
    | with_reducible exact lapPerm he sc.index 104 (by decide)
    | with_reducible exact lapPerm he sc.index 112 (by decide)

theorem safeRoute (ha : Admitted e m a) (he : Entry m a) (le : low a.preset ≤ total m a) :
    Safe e a ((route m a 0).flatMap (lapLog e)) :=
  Safe.concat _ _ (route_prop (P := fun x => Safe e a (lapLog e x)) (beginScan le)
    (fun _ sc => safeLap ha he sc))

theorem safeResult (ha : Admitted e m a) (he : Entry m a) :
    Safe e a (resultLog e) := by
  apply localSafe
  all_goals simp only [resultLog,ev,rd,wr,calls,All,List.flatMap_cons,List.flatMap_nil,
    List.filterMap_cons,List.filterMap_nil,Option.map_none,List.cons_append,List.nil_append,
    List.forall_mem_cons,List.forall_mem_nil,and_true]
  all_goals repeat' with_reducible apply And.intro
  all_goals first
    | exact fun _ h => False.elim (List.not_mem_nil h)
    | (unfold depth;with_reducible exact depthFrame ha)

theorem safeloadCountLog (ha : Admitted e m a) (he : Entry m a) : Safe e a (loadCountLog e a) := by
  unfold loadCountLog;split <;> apply localSafe
  all_goals simp only [loadCountLog,ev,rd,wr,calls,All,List.flatMap_cons,List.flatMap_nil,
    List.filterMap_cons,List.filterMap_nil,Option.map_none,List.cons_append,List.nil_append,
    List.forall_mem_cons,List.forall_mem_nil,and_true]
  all_goals repeat' with_reducible apply And.intro
  all_goals first
    | exact fun _ h => False.elim (List.not_mem_nil h)
    | (unfold depth;with_reducible exact depthFrame ha)
    | with_reducible exact inputPerm (countInput he)

theorem safeloadBaseLog (ha : Admitted e m a) (he : Entry m a) : Safe e a (loadBaseLog e a) := by
  unfold loadBaseLog;split <;> apply localSafe
  all_goals simp only [loadBaseLog,ev,rd,wr,calls,All,List.flatMap_cons,List.flatMap_nil,
    List.filterMap_cons,List.filterMap_nil,Option.map_none,List.cons_append,List.nil_append,
    List.forall_mem_cons,List.forall_mem_nil,and_true]
  all_goals repeat' with_reducible apply And.intro
  all_goals first
    | exact fun _ h => False.elim (List.not_mem_nil h)
    | (unfold depth;with_reducible exact depthFrame ha)
    | with_reducible exact inputPerm (baseInput he)

theorem safeFallback (ha : Admitted e m a) (he : Entry m a) : Safe e a (fallbackLog e m a) := by
  unfold fallbackLog
  refine (safeloadCountLog ha he).join (Safe.join ?_ ?_)
  · apply localSafe
    all_goals simp only [checkLog,ev,rd,wr,calls,All,List.flatMap_cons,List.flatMap_nil,
      List.filterMap_cons,List.filterMap_nil,Option.map_none,List.cons_append,List.nil_append,
      List.forall_mem_cons,List.forall_mem_nil,and_true]
    all_goals repeat' with_reducible apply And.intro
    all_goals first
      | exact fun _ h => False.elim (List.not_mem_nil h)
      | (unfold depth;with_reducible exact depthFrame ha)

  split
  · apply localSafe <;> simp [All,calls]
  rename_i ge
  refine (safeloadBaseLog ha he).join (Safe.join ?_ ?_)
  · apply localSafe
    all_goals simp only [fallbackLog,ev,rd,wr,calls,All,List.flatMap_cons,List.flatMap_nil,
      List.filterMap_cons,List.filterMap_nil,Option.map_none,List.cons_append,List.nil_append,
      List.forall_mem_cons,List.forall_mem_nil,and_true]
    all_goals repeat' with_reducible apply And.intro
    all_goals first
      | exact fun _ h => False.elim (List.not_mem_nil h)
      | (unfold depth;with_reducible exact depthFrame ha)
      | with_reducible exact inputPerm (epochInput he)

  · exact (safeRoute ha he (Nat.le_of_not_lt ge)).join (safeResult ha he)

theorem safeLookup (ha : Admitted e m a) (he : Entry m a) {b : Lantern.Reference.Memory} (pick : Selection m b a (area e) i) :
    Safe e a (lookupLog e m a i) := by
  unfold lookupLog
  refine Safe.join (safeSelect ha he) ?_
  split
  · exact safeFallback ha he
  rename_i hit
  refine Safe.join ?_ (safeResult ha he)
  apply localSafe
  all_goals simp only [lookupLog,ev,rd,wr,calls,All,List.flatMap_cons,List.flatMap_nil,
    List.filterMap_cons,List.filterMap_nil,Option.map_none,List.cons_append,List.nil_append,
    List.forall_mem_cons,List.forall_mem_nil,and_true]
  all_goals repeat' with_reducible apply And.intro
  all_goals first
    | exact fun _ h => False.elim (List.not_mem_nil h)
    | (unfold depth;with_reducible exact depthFrame ha)
    | with_reducible exact inputPerm (pick.input hit)


end Lantern.Proofs.ARM64.GetCommitteeCountPerSlot

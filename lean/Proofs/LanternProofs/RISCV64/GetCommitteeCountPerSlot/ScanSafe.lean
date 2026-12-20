import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.RISCV64.GetCommitteeCountPerSlot.Local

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
  all_goals simp only [lap,Lap.ptr,quiet,rwEvent,row,calls,All,List.flatMap_cons,List.flatMap_nil,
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

theorem safeResult (ha : Admitted e m a) (he : Entry m a) (pr : Preset) (k : Nat) :
    Safe e a (resultLog e pr k) := by
  unfold resultLog;split_ifs <;> apply localSafe
  all_goals simp only [resultLog,quiet,rwEvent,row,calls,All,List.flatMap_cons,List.flatMap_nil,
    List.filterMap_cons,List.filterMap_nil,Option.map_none,List.cons_append,List.nil_append,
    List.forall_mem_cons,List.forall_mem_nil,and_true]
  all_goals repeat' with_reducible apply And.intro
  all_goals first
    | exact fun _ h => False.elim (List.not_mem_nil h)
    | (unfold depth;with_reducible exact depthFrame ha)

theorem safeFallback (ha : Admitted e m a) (he : Entry m a) : Safe e a (fallbackLog e m a) := by
  unfold fallbackLog
  apply Safe.join
  · apply localSafe
    all_goals simp only [fallbackLog,quiet,rwEvent,row,calls,All,List.flatMap_cons,List.flatMap_nil,
      List.filterMap_cons,List.filterMap_nil,Option.map_none,List.cons_append,List.nil_append,
      List.forall_mem_cons,List.forall_mem_nil,and_true]
    all_goals repeat' with_reducible apply And.intro
    all_goals first
      | exact fun _ h => False.elim (List.not_mem_nil h)
      | (unfold depth;with_reducible exact depthFrame ha)
      | with_reducible exact inputPerm (countInput he)

  split
  · apply localSafe <;> simp [All,calls]
  rename_i ge
  apply Safe.join
  · apply localSafe
    all_goals simp only [fallbackLog,quiet,rwEvent,row,calls,All,List.flatMap_cons,List.flatMap_nil,
      List.filterMap_cons,List.filterMap_nil,Option.map_none,List.cons_append,List.nil_append,
      List.forall_mem_cons,List.forall_mem_nil,and_true]
    all_goals repeat' with_reducible apply And.intro
    all_goals first
      | exact fun _ h => False.elim (List.not_mem_nil h)
      | (unfold depth;with_reducible exact depthFrame ha)
      | with_reducible exact inputPerm (baseInput he)
      | with_reducible exact inputPerm (epochInput he)

  · exact (safeRoute ha he (Nat.le_of_not_lt ge)).join (safeResult ha he _ _)

theorem safeLookup (ha : Admitted e m a) (he : Entry m a) {b : Lantern.Reference.Memory} (pick : Selection m b a (area e) i) :
    Safe e a (lookupLog e m a i) := by
  unfold lookupLog
  apply Safe.join
  · apply localSafe
    all_goals simp only [lookupLog,quiet,rwEvent,row,calls,All,List.flatMap_cons,List.flatMap_nil,
      List.filterMap_cons,List.filterMap_nil,Option.map_none,List.cons_append,List.nil_append,
      List.forall_mem_cons,List.forall_mem_nil,and_true]
    all_goals repeat' with_reducible apply And.intro
    all_goals first
      | exact fun _ h => False.elim (List.not_mem_nil h)
      | (unfold depth;with_reducible exact depthFrame ha)
      | (apply framePermitted ha <;> simp only [area] <;> omega)

  split
  · exact safeFallback ha he
  rename_i hit
  refine Safe.join ?_ (safeResult ha he _ _)
  apply localSafe
  all_goals simp only [lookupLog,quiet,rwEvent,row,calls,All,List.flatMap_cons,List.flatMap_nil,
    List.filterMap_cons,List.filterMap_nil,Option.map_none,List.cons_append,List.nil_append,
    List.forall_mem_cons,List.forall_mem_nil,and_true]
  all_goals repeat' with_reducible apply And.intro
  all_goals first
    | exact fun _ h => False.elim (List.not_mem_nil h)
    | (unfold depth;with_reducible exact depthFrame ha)
    | with_reducible exact inputPerm (pick.input hit)


end Lantern.Proofs.RISCV64.GetCommitteeCountPerSlot

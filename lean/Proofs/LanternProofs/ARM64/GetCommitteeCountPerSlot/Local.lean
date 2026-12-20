import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.ARM64.GetCommitteeCountPerSlot.Safe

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

theorem safeBegin (ha : Admitted e m a) (he : Entry m a) :
    Safe e a (beginLog e a) := by
  unfold beginLog capacityLog loadSizeLog;split <;> apply localSafe
  all_goals simp only [beginLog,saveLog,capacityLog,firstLog,ev,rd,wr,calls,All,List.flatMap_cons,List.flatMap_nil,
    List.filterMap_cons,List.filterMap_nil,Option.map_none,List.cons_append,List.nil_append,
    List.forall_mem_cons,List.forall_mem_nil,and_true]
  all_goals repeat' with_reducible apply And.intro
  all_goals first
    | exact fun _ h => False.elim (List.not_mem_nil h)
    | (unfold depth;with_reducible exact depthFrame ha)
    | (unfold depth;with_reducible exact depthTop e)
    | with_reducible exact inputPerm (countInput he)
    | with_reducible exact inputPerm (scratchInput he)
    | (apply framePermitted ha <;> simp only [slot,srcAt,dstAt,area] <;> omega)

theorem safeEnd (ha : Admitted e m a) (he : Entry m a) (bad : Bool) :
    Safe e a (endLog e a bad) := by
  cases bad <;> apply localSafe
  all_goals simp only [Bool.false_eq_true,↓reduceIte,endLog,restoreLog,ev,rd,wr,calls,All,List.flatMap_cons,List.flatMap_nil,
    List.filterMap_cons,List.filterMap_nil,Option.map_none,List.cons_append,List.nil_append,
    List.forall_mem_cons,List.forall_mem_nil,and_true]
  all_goals repeat' with_reducible apply And.intro
  all_goals first
    | exact fun _ h => False.elim (List.not_mem_nil h)
    | (unfold depth;with_reducible exact depthFrame ha)
    | with_reducible exact outPerm he
    | (apply framePermitted ha <;> simp only [slot,srcAt,dstAt,area] <;> omega)

theorem safeSetupSeed (ha : Admitted e m a) (he : Entry m a) :
    Safe e a (setupSeedLog e) := by
  apply localSafe
  all_goals simp only [setupSeedLog,ev,rd,wr,calls,All,List.flatMap_cons,List.flatMap_nil,
    List.filterMap_cons,List.filterMap_nil,Option.map_none,List.cons_append,List.nil_append,
    List.forall_mem_cons,List.forall_mem_nil,and_true]
  all_goals repeat' with_reducible apply And.intro
  all_goals first
    | exact fun _ h => False.elim (List.not_mem_nil h)
    | (unfold depth;with_reducible exact depthFrame ha)
    | (apply framePermitted ha <;> simp only [slot,srcAt,dstAt,area] <;> omega)

theorem safeProbe (ha : Admitted e m a) (he : Entry m a) (hc : Cache m a) :
    Safe e a (probeLog e a) := by
  apply localSafe
  all_goals simp only [probeLog,startQueryLog,copyLog,endQueryLog,ev,rd,wr,calls,All,List.flatMap_cons,List.flatMap_nil,
    List.filterMap_cons,List.filterMap_nil,Option.map_none,List.cons_append,List.nil_append,
    List.forall_mem_cons,List.forall_mem_nil,and_true]
  all_goals repeat' with_reducible apply And.intro
  all_goals first
    | exact fun _ h => False.elim (List.not_mem_nil h)
    | (unfold depth;with_reducible exact depthFrame ha)
    | with_reducible exact inputPerm (epochInput he)
    | with_reducible exact inputPerm (capacityInput hc)
    | (apply framePermitted ha <;> simp only [slot,srcAt,dstAt,area] <;> omega)

theorem safeSetupKey (ha : Admitted e m a) (he : Entry m a) :
    Safe e a (setupKeyLog e) := by
  apply localSafe
  all_goals simp only [setupKeyLog,ev,rd,wr,calls,All,List.flatMap_cons,List.flatMap_nil,
    List.filterMap_cons,List.filterMap_nil,Option.map_none,List.cons_append,List.nil_append,
    List.forall_mem_cons,List.forall_mem_nil,and_true]
  all_goals repeat' with_reducible apply And.intro
  all_goals first
    | exact fun _ h => False.elim (List.not_mem_nil h)
    | (unfold depth;with_reducible exact depthFrame ha)

theorem safeTestCache (ha : Admitted e m a) (he : Entry m a) :
    Safe e a (testCacheLog e) := by
  apply localSafe
  all_goals simp only [testCacheLog,ev,rd,wr,calls,All,List.flatMap_cons,List.flatMap_nil,
    List.filterMap_cons,List.filterMap_nil,Option.map_none,List.cons_append,List.nil_append,
    List.forall_mem_cons,List.forall_mem_nil,and_true]
  all_goals repeat' with_reducible apply And.intro
  all_goals first
    | exact fun _ h => False.elim (List.not_mem_nil h)
    | (unfold depth;with_reducible exact depthFrame ha)

theorem safeTestSeed (ha : Admitted e m a) (he : Entry m a) :
    Safe e a (testSeedLog e) := by
  apply localSafe
  all_goals simp only [testSeedLog,ev,rd,wr,calls,All,List.flatMap_cons,List.flatMap_nil,
    List.filterMap_cons,List.filterMap_nil,Option.map_none,List.cons_append,List.nil_append,
    List.forall_mem_cons,List.forall_mem_nil,and_true]
  all_goals repeat' with_reducible apply And.intro
  all_goals first
    | exact fun _ h => False.elim (List.not_mem_nil h)
    | (unfold depth;with_reducible exact depthFrame ha)

theorem safeTestKey (ha : Admitted e m a) (he : Entry m a) :
    Safe e a (testKeyLog e) := by
  apply localSafe
  all_goals simp only [testKeyLog,ev,rd,wr,calls,All,List.flatMap_cons,List.flatMap_nil,
    List.filterMap_cons,List.filterMap_nil,Option.map_none,List.cons_append,List.nil_append,
    List.forall_mem_cons,List.forall_mem_nil,and_true]
  all_goals repeat' with_reducible apply And.intro
  all_goals first
    | exact fun _ h => False.elim (List.not_mem_nil h)
    | (unfold depth;with_reducible exact depthFrame ha)

theorem safeSelect (ha : Admitted e m a) (he : Entry m a) :
    Safe e a (selectLog e) := by
  apply localSafe
  all_goals simp only [selectLog,ev,rd,wr,calls,All,List.flatMap_cons,List.flatMap_nil,
    List.filterMap_cons,List.filterMap_nil,Option.map_none,List.cons_append,List.nil_append,
    List.forall_mem_cons,List.forall_mem_nil,and_true]
  all_goals repeat' with_reducible apply And.intro
  all_goals first
    | exact fun _ h => False.elim (List.not_mem_nil h)
    | (unfold depth;with_reducible exact depthFrame ha)
    | (apply framePermitted ha <;> simp only [slot,srcAt,dstAt,area] <;> omega)

theorem safeReturn (ha : Admitted e m a) (he : Entry m a) (bad : Bool) : Safe e a (returnLog e bad) := by
  apply localSafe
  all_goals simp only [returnLog,returnEvent,ev,rd,wr,calls,All,List.flatMap_cons,List.flatMap_nil,
    List.filterMap_cons,List.filterMap_nil,Option.map_none,List.cons_append,List.nil_append,
    List.forall_mem_cons,List.forall_mem_nil,and_true]
  all_goals repeat' with_reducible apply And.intro
  all_goals first
    | exact fun _ h => False.elim (List.not_mem_nil h)
    | (unfold depth;rw [BitVec.sub_self];decide)



end Lantern.Proofs.ARM64.GetCommitteeCountPerSlot

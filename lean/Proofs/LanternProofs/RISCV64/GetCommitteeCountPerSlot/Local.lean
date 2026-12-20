import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.RISCV64.GetCommitteeCountPerSlot.Safe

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

theorem safeBegin (ha : Admitted e m a) (he : Entry m a) :
    Safe e a (beginLog e a) := by
  apply localSafe
  all_goals simp only [beginLog,saveLog,capacityLog,entryEvent,quiet,rwEvent,row,calls,All,List.flatMap_cons,List.flatMap_nil,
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
  all_goals simp only [Bool.false_eq_true,↓reduceIte,endLog,restoreLog,quiet,rwEvent,row,calls,All,List.flatMap_cons,List.flatMap_nil,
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
  all_goals simp only [setupSeedLog,quiet,rwEvent,row,calls,All,List.flatMap_cons,List.flatMap_nil,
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
  all_goals simp only [probeLog,startQueryLog,copyLog,endQueryLog,quiet,rwEvent,row,calls,All,List.flatMap_cons,List.flatMap_nil,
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
  all_goals simp only [setupKeyLog,quiet,rwEvent,row,calls,All,List.flatMap_cons,List.flatMap_nil,
    List.filterMap_cons,List.filterMap_nil,Option.map_none,List.cons_append,List.nil_append,
    List.forall_mem_cons,List.forall_mem_nil,and_true]
  all_goals repeat' with_reducible apply And.intro
  all_goals first
    | exact fun _ h => False.elim (List.not_mem_nil h)
    | (unfold depth;with_reducible exact depthFrame ha)

theorem safeTestCache (ha : Admitted e m a) (he : Entry m a) :
    Safe e a (testCacheLog e) := by
  apply localSafe
  all_goals simp only [testCacheLog,quiet,rwEvent,row,calls,All,List.flatMap_cons,List.flatMap_nil,
    List.filterMap_cons,List.filterMap_nil,Option.map_none,List.cons_append,List.nil_append,
    List.forall_mem_cons,List.forall_mem_nil,and_true]
  all_goals repeat' with_reducible apply And.intro
  all_goals first
    | exact fun _ h => False.elim (List.not_mem_nil h)
    | (unfold depth;with_reducible exact depthFrame ha)

theorem safeTestSeed (ha : Admitted e m a) (he : Entry m a) :
    Safe e a (testSeedLog e) := by
  apply localSafe
  all_goals simp only [testSeedLog,quiet,rwEvent,row,calls,All,List.flatMap_cons,List.flatMap_nil,
    List.filterMap_cons,List.filterMap_nil,Option.map_none,List.cons_append,List.nil_append,
    List.forall_mem_cons,List.forall_mem_nil,and_true]
  all_goals repeat' with_reducible apply And.intro
  all_goals first
    | exact fun _ h => False.elim (List.not_mem_nil h)
    | (unfold depth;with_reducible exact depthFrame ha)

theorem safeTestKey (ha : Admitted e m a) (he : Entry m a) :
    Safe e a (testKeyLog e) := by
  apply localSafe
  all_goals simp only [testKeyLog,quiet,rwEvent,row,calls,All,List.flatMap_cons,List.flatMap_nil,
    List.filterMap_cons,List.filterMap_nil,Option.map_none,List.cons_append,List.nil_append,
    List.forall_mem_cons,List.forall_mem_nil,and_true]
  all_goals repeat' with_reducible apply And.intro
  all_goals first
    | exact fun _ h => False.elim (List.not_mem_nil h)
    | (unfold depth;with_reducible exact depthFrame ha)

theorem safeReturn (ha : Admitted e m a) (he : Entry m a) (bad : Bool) : Safe e a (returnLog e bad) := by
  apply localSafe
  all_goals simp only [returnLog,returnEvent,quiet,rwEvent,row,calls,All,List.flatMap_cons,List.flatMap_nil,
    List.filterMap_cons,List.filterMap_nil,Option.map_none,List.cons_append,List.nil_append,
    List.forall_mem_cons,List.forall_mem_nil,and_true]
  all_goals repeat' with_reducible apply And.intro
  all_goals first
    | exact fun _ h => False.elim (List.not_mem_nil h)
    | (unfold depth;rw [BitVec.sub_self];decide)



end Lantern.Proofs.RISCV64.GetCommitteeCountPerSlot

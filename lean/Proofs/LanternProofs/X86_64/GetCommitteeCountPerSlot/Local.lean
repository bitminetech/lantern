import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.X86_64.GetCommitteeCountPerSlot.Safe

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

theorem safeBegin (ha : Admitted e m a) (he : Entry m a) :
    All e a (beginAccess e a) := by
  simp only [beginAccess,saveAccess,rd,wr,List.append_assoc,List.cons_append,List.nil_append,
    All,List.forall_mem_cons,List.forall_mem_nil,and_true]
  repeat' with_reducible apply And.intro
  all_goals first
    | exact fun _ h => False.elim (List.not_mem_nil h)
    | with_reducible exact inputPerm (countInput he)
    | with_reducible exact inputPerm (scratchInput he)
    | (apply framePermitted ha <;> simp only [slot,srcAt,dstAt,area] <;> omega)

theorem safeEnd (ha : Admitted e m a) (he : Entry m a) (bad : Bool) :
    All e a (endAccess e a bad) := by
  cases bad <;> simp only [Bool.false_eq_true,↓reduceIte,endAccess,restoreAccess,rd,wr,List.append_assoc,List.cons_append,List.nil_append,
    All,List.forall_mem_cons,List.forall_mem_nil,and_true]
  all_goals repeat' with_reducible apply And.intro
  all_goals first
    | exact fun _ h => False.elim (List.not_mem_nil h)
    | with_reducible exact outPerm he
    | (apply framePermitted ha <;> simp only [slot,srcAt,dstAt,area] <;> omega)

theorem safeSetupSeed (ha : Admitted e m a) (he : Entry m a) :
    All e a (setupSeedAccess e) := by
  simp only [setupSeedAccess,rd,wr,List.append_assoc,List.cons_append,List.nil_append,
    All,List.forall_mem_cons,List.forall_mem_nil,and_true]
  repeat' with_reducible apply And.intro
  all_goals first
    | exact fun _ h => False.elim (List.not_mem_nil h)
    | (apply framePermitted ha <;> simp only [slot,srcAt,dstAt,area] <;> omega)

theorem safeProbe (ha : Admitted e m a) (he : Entry m a) (hc : Cache m a) :
    All e a (probeAccess e a) := by
  simp only [probeAccess,startQueryAccess,copyAccess,endQueryAccess,rd,wr,List.append_assoc,List.cons_append,List.nil_append,
    All,List.forall_mem_cons,List.forall_mem_nil,and_true]
  repeat' with_reducible apply And.intro
  all_goals first
    | exact fun _ h => False.elim (List.not_mem_nil h)
    | with_reducible exact inputPerm (epochInput he)
    | with_reducible exact inputPerm (capacityInput hc)
    | (apply framePermitted ha <;> simp only [slot,srcAt,dstAt,area] <;> omega)

theorem safeSelect (ha : Admitted e m a) (he : Entry m a) :
    All e a (selectAccess e) := by
  simp only [selectAccess,rd,wr,List.append_assoc,List.cons_append,List.nil_append,
    All,List.forall_mem_cons,List.forall_mem_nil,and_true]
  repeat' with_reducible apply And.intro
  all_goals first
    | exact fun _ h => False.elim (List.not_mem_nil h)
    | (apply framePermitted ha <;> simp only [slot,srcAt,dstAt,area] <;> omega)

end Lantern.Proofs.X86_64.GetCommitteeCountPerSlot

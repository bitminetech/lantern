import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.X86_64.GetCommitteeCountPerSlot.Safety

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

variable {l : Log}

theorem beginSteps (e : Setup) (a : Args) : (beginLog e a).length ≤ 40 := by
  simp only [beginLog,capacityLog,saveLog,endLog,returnLog,restoreLog,resultLog,List.length_cons,List.length_nil,List.length_append,Bool.false_eq_true,↓reduceIte] ; omega

theorem endSteps (e : Setup) (a : Args) (bad : Bool) :
    (endLog e a bad ++ returnLog e bad).length ≤ 20 := by
  cases bad <;> simp only [beginLog,capacityLog,saveLog,endLog,returnLog,restoreLog,resultLog,List.length_cons,List.length_nil,List.length_append,Bool.false_eq_true,↓reduceIte] <;> omega

theorem resultSteps (e : Setup) :
    (resultLog e).length ≤ 8 := by
  simp only [beginLog,capacityLog,saveLog,endLog,returnLog,restoreLog,resultLog,List.length_cons,List.length_nil,List.length_append,Bool.false_eq_true,↓reduceIte] ; omega

theorem fallbackSteps (e : Setup) (m : Lantern.Reference.Memory) (a : Args) :
    (fallbackLog e m a).length ≤ 30 + 10 * total m a := by
  unfold fallbackLog
  split
  · simp only [List.length_append,List.length_cons,List.length_nil] ; omega
  · rename_i high
    have routeBound := routeCost e (beginScan (Nat.le_of_not_lt high))
    have resultBound := resultSteps e
    simp only [List.length_append,List.length_cons,List.length_nil] ; omega

theorem lookupSteps (e : Setup) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) :
    (lookupLog e m a i).length ≤ 52 + 10 * total m a := by
  unfold lookupLog selectLog
  split
  · have fb := fallbackSteps e m a
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  · have resultBound := resultSteps e
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega

theorem SeedEvidence.cost (ha : Admitted e m a) (he : Entry m a) (h : SeedEvidence e m a s t l) :
    (seedStage e l).length ≤ 20 + Lantern.X86_64.lantern_get_seed.stepBound m (seedArgs a 0) := by
  obtain ⟨c,d,f,_,visit,_⟩ := h
  have ep := sameWord (visit.before.epoch (space ha) he) (x := a.epoch) le_rfl le_rfl
  have raw : l.length ≤ Lantern.X86_64.lantern_get_seed.stepBound d.mem.read (seedArgs a (area e)) :=
    visit.receipt.guarantees.steps
  have bound : l.length ≤ Lantern.X86_64.lantern_get_seed.stepBound m (seedArgs a 0) := by
    unfold Lantern.X86_64.lantern_get_seed.stepBound Lantern.Proofs.X86_64.lantern_get_seed.stepBound at raw ⊢
    simp only [seedArgs,ep] at raw ⊢
    exact raw
  clear raw ep
  simp only [seedStage,seedLog,setupSeedLog,testSeedLog,
    List.length_append,List.length_cons,List.length_nil]
  omega

theorem KeyEvidence.cost (h : KeyEvidence e m a s t l) :
    (keyStage e l).length ≤ 12 + 48 := by
  obtain ⟨c,d,f,_,visit,_⟩ := h
  have bound : l.length ≤ 48 :=
    Nat.le_trans visit.receipt.guarantees.steps (by change 48 ≤ 48;decide)
  simp only [keyStage,keyLog,setupKeyLog,testKeyLog,
    List.length_append,List.length_cons,List.length_nil]
  omega

theorem FindEvidence.cost (h : FindEvidence e m a s t i l) :
    (findStage e l).length ≤ 72 + 751 := by
  obtain ⟨c,d,f,_,visit,_⟩ := h
  have bound : l.length ≤ 751 :=
    Nat.le_trans visit.receipt.guarantees.steps (by change 751 ≤ 751;decide)
  simp only [findStage,findLog,probeLog,startQueryLog,copyLog,endQueryLog,
    List.length_append,List.length_cons,List.length_nil]
  omega

theorem Computation.cost (ha : Admitted e m a) (he : Entry m a) (h : Computation e m a s t l) :
    l.length ≤ 1000 + 10 * total m a + Lantern.X86_64.lantern_get_seed.stepBound m (seedArgs a 0) := by
  have test : (testCacheLog e).length ≤ 3 := by simp [testCacheLog]
  cases h with
  | direct _ _ _ =>
    have fb := fallbackSteps e m a
    rw [List.length_append];omega
  | overflow _ _ _ seeded _ =>
    have fb := fallbackSteps e m a
    have sd := seeded.cost ha he
    simp only [List.length_append]
    omega
  | @checked _ _ c d f g i x y z _ seeded keyed searched _ _ =>
    have lk := lookupSteps e m a i
    have sd := seeded.cost ha he
    have ky := keyed.cost
    have fn := searched.cost
    simp only [List.length_append]
    omega

theorem Execution.cost (ha : Admitted e m a) (he : Entry m a) (h : Execution e m a l) :
    l.length ≤ stepBound m a := by
  have first := beginSteps e a
  unfold stepBound
  cases h with
  | short _ _ _ =>
    have last := endSteps e a true
    rw [List.length_append]
    omega
  | full _ _ performed _ =>
    have last := endSteps e a false
    have mid := performed.cost ha he
    rw [List.length_append,List.length_append]
    omega

end Lantern.Proofs.X86_64.GetCommitteeCountPerSlot

import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.RISCV64.GetCommitteeCountPerSlot.Safety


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

variable {l : List Event}

theorem beginSteps (e : Setup) (a : Args) : (beginLog e a).length ≤ 40 := by
  simp only [beginLog,capacityLog,saveLog,endLog,returnLog,restoreLog,resultLog,List.length_cons,List.length_nil,List.length_append,Bool.false_eq_true,↓reduceIte] ; omega

theorem endSteps (e : Setup) (a : Args) (bad : Bool) :
    (endLog e a bad ++ returnLog e bad).length ≤ 20 := by
  cases bad <;> simp only [beginLog,capacityLog,saveLog,endLog,returnLog,restoreLog,resultLog,List.length_cons,List.length_nil,List.length_append,Bool.false_eq_true,↓reduceIte] <;> omega

theorem resultSteps (e : Setup) (pr : Preset) (k : Nat) :
    (resultLog e pr k).length ≤ 8 := by
  unfold resultLog;split_ifs <;> simp only [beginLog,capacityLog,saveLog,endLog,returnLog,restoreLog,resultLog,List.length_cons,List.length_nil,List.length_append,Bool.false_eq_true,↓reduceIte] <;> omega

theorem fallbackSteps (e : Setup) (m : Lantern.Reference.Memory) (a : Args) :
    (fallbackLog e m a).length ≤ 30 + 10 * total m a := by
  unfold fallbackLog
  split
  · simp only [List.length_append,List.length_cons,List.length_nil] ; omega
  · rename_i high
    have routeBound := routeCost e (beginScan (Nat.le_of_not_lt high))
    have resultBound := resultSteps e a.preset (tally m a (route m a 0).length)
    simp only [List.length_append,List.length_cons,List.length_nil] ; omega

theorem lookupSteps (e : Setup) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) :
    (lookupLog e m a i).length ≤ 52 + 10 * total m a := by
  unfold lookupLog
  split
  · have fb := fallbackSteps e m a
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  · have resultBound := resultSteps e a.preset (u64At m (Lantern.Reference.GetCommitteeCountPerSlot.row a i+16))
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega

theorem SeedEvidence.cost (h : SeedEvidence e m a s t l) :
    (seedStage e l).length ≤ 20 + Lantern.RISCV64.lantern_get_seed.stepBound m (seedArgs a 0) := by
  obtain ⟨u₀,d,u₁,f,visit⟩ := h
  have bound : l.length ≤ Lantern.RISCV64.lantern_get_seed.stepBound m (seedArgs a 0) := visit.receipt.guarantees.steps
  simp only [seedStage,seedLog,setupSeedLog,testSeedLog,
    List.length_append,List.length_cons,List.length_nil]
  omega

theorem KeyEvidence.cost (h : KeyEvidence e m a s t l) :
    (keyStage e l).length ≤ 12 + 48 := by
  obtain ⟨u₀,d,u₁,f,visit⟩ := h
  have bound : l.length ≤ 48 :=
    Nat.le_trans visit.receipt.guarantees.steps (by change 48 ≤ 48;decide)
  simp only [keyStage,keyLog,setupKeyLog,testKeyLog,
    List.length_append,List.length_cons,List.length_nil]
  omega

theorem FindEvidence.cost (h : FindEvidence e m a s t i l) :
    (findStage e a l).length ≤ 72 + 751 := by
  obtain ⟨u₀,d,u₁,f,visit,_⟩ := h
  have bound : l.length ≤ 751 :=
    Nat.le_trans visit.receipt.guarantees.steps (by change 255 ≤ 751;decide)
  simp only [findStage,findLog,probeLog,startQueryLog,copyLog,endQueryLog,
    List.length_append,List.length_cons,List.length_nil]
  omega

theorem Computation.cost (_ha : Admitted e m a) (_he : Entry m a) (h : Computation e m a s t l) :
    l.length ≤ 1000 + 10 * total m a + Lantern.RISCV64.lantern_get_seed.stepBound m (seedArgs a 0) := by
  have test : (testCacheLog e).length ≤ 3 := by simp [testCacheLog]
  cases h with
  | direct _ =>
    have fb := fallbackSteps e m a
    rw [List.length_append];omega
  | overflow _ _ seeded =>
    have fb := fallbackSteps e m a
    have sd := seeded.cost
    simp only [List.length_append]
    omega
  | @checked _ _ c d f g i x y z seeded keyed searched _ =>
    have lk := lookupSteps e m a i
    have sd := seeded.cost
    have ky := keyed.cost
    have fn := searched.cost
    simp only [List.length_append]
    omega

theorem Execution.cost (ha : Admitted e m a) (he : Entry m a) (h : Execution e m a l) :
    l.length ≤ stepBound m a := by
  have first := beginSteps e a
  unfold stepBound
  cases h with
  | short _ =>
    have last := endSteps e a true
    rw [List.length_append]
    omega
  | full _ performed =>
    have last := endSteps e a false
    have mid := performed.cost ha he
    rw [List.length_append,List.length_append]
    omega

end Lantern.Proofs.RISCV64.GetCommitteeCountPerSlot

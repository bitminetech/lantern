import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.RISCV64.GetCommitteeCountPerSlot.Compose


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

variable {d : Setup} {b : Lantern.Reference.Memory} {l k : List Event}
  {s' t' : CPU}

theorem pairComputation (ha : Admitted e m a) (hb : Admitted d b a) (he : Entry m a) (hf : Entry b a)
    (eq : Related e d) (data : Shared m b a)
    (x : Computation e m a s t l) (y : Computation d b a s' t' k) :
    Paired e d l k := by
  have failed : failedSeed b a = failedSeed m a := by unfold failedSeed;rw [data.seedEq he]
  cases x with
  | direct absent₁ =>
    cases y with
    | direct absent₂ =>
      exact (eq.same eq.testCacheLogEq).append
        (eq.same (eq.fallbackEq he data))
    | overflow present₂ flag₂ seeded₂ => exact (present₂ absent₁).elim
    | checked present₂ flag₂ seeded₂ keyed₂ searched₂ pick₂ => exact (present₂ absent₁).elim
  | overflow present₁ flag₁ seeded₁ =>
    cases y with
    | direct absent₂ => exact (present₁ absent₂).elim
    | overflow present₂ flag₂ seeded₂ =>
      have sd := pairSeedStage ha hb he hf eq data seeded₁ seeded₂
      exact ((eq.same eq.testCacheLogEq).append sd).append
        (eq.same (eq.fallbackEq he data))
    | checked present₂ flag₂ seeded₂ keyed₂ searched₂ pick₂ => rw [failed,flag₁] at flag₂;contradiction
  | checked present₁ flag₁ seeded₁ keyed₁ searched₁ pick₁ =>
    cases y with
    | direct absent₂ => exact (present₁ absent₂).elim
    | overflow present₂ flag₂ seeded₂ => rw [failed,flag₁] at flag₂;contradiction
    | checked present₂ flag₂ seeded₂ keyed₂ searched₂ pick₂ =>
      obtain ⟨idx,find⟩ := pairFindStage ha hb he hf eq data present₁ searched₁ searched₂
      subst_vars
      have sd := pairSeedStage ha hb he hf eq data seeded₁ seeded₂
      have ky := pairKeyStage ha hb he hf eq data keyed₁ keyed₂
      exact ((((eq.same eq.testCacheLogEq).append sd).append ky).append find).append
        (eq.same (eq.lookupEq he data pick₁))

theorem pairExecution (ha : Admitted e m a) (hb : Admitted d b a) (he : Entry m a) (hf : Entry b a)
    (eq : Related e d) (data : Shared m b a)
    (x : Execution e m a l) (y : Execution d b a k) :
    Paired e d l k := by
  have req := (stateHeader he data.state).2.2
  cases x with
  | short lt =>
    cases y with
    | full le _ => omega
    | short _ =>
      exact (eq.same (eq.beginLogEq a)).append
        ((eq.same (eq.endLogEq a true)).append (eq.same (eq.returnLogEq true)))
  | full le run =>
    cases y with
    | short lt => omega
    | full _ run' =>
      have inner := pairComputation ha hb he hf eq data run run'
      exact (eq.same (eq.beginLogEq a)).append
        (inner.append ((eq.same (eq.endLogEq a false)).append (eq.same (eq.returnLogEq false))))

end Lantern.Proofs.RISCV64.GetCommitteeCountPerSlot

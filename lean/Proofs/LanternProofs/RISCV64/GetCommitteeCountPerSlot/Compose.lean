import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.RISCV64.GetCommitteeCountPerSlot.MatchLogs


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


theorem pairSeedStage (ha : Admitted e m a) (hb : Admitted d b a) (he : Entry m a) (hf : Entry b a)
    (eq : Related e d) (data : Shared m b a)
    (x : SeedEvidence e m a s t l) (y : SeedEvidence d b a s' t' k) :
    Paired e d (seedStage e l) (seedStage d k) := by
  obtain ⟨_,_,_,_,vx⟩ := x
  obtain ⟨_,_,_,_,vy⟩ := y
  have pair := relatedSeed ha hb he hf eq data vx vy
  have head₁ : seedLog e l = [quiet e (seedPC e),branchEvent e (seedPC e) e.layout.seed] ++ l := rfl
  have head₂ : seedLog d k = [quiet d (seedPC d),branchEvent d (seedPC d) d.layout.seed] ++ k := rfl
  unfold seedStage
  rw [head₁,head₂,List.append_assoc (setupSeedLog e),List.append_assoc (setupSeedLog d)]
  exact (eq.same eq.setupSeedLogEq).append
    (((eq.same eq.seedHead).append pair).append (eq.same eq.testSeedLogEq))

theorem pairKeyStage (ha : Admitted e m a) (hb : Admitted d b a) (he : Entry m a) (hf : Entry b a)
    (eq : Related e d) (data : Shared m b a)
    (x : KeyEvidence e m a s t l) (y : KeyEvidence d b a s' t' k) :
    Paired e d (keyStage e l) (keyStage d k) := by
  obtain ⟨_,_,_,_,vx⟩ := x
  obtain ⟨_,_,_,_,vy⟩ := y
  have pair := relatedKey ha hb he hf eq data vx vy
  have head₁ : keyLog e l = [quiet e (keyPC e),branchEvent e (keyPC e) e.layout.key] ++ l := rfl
  have head₂ : keyLog d k = [quiet d (keyPC d),branchEvent d (keyPC d) d.layout.key] ++ k := rfl
  unfold keyStage
  rw [head₁,head₂,List.append_assoc (setupKeyLog e),List.append_assoc (setupKeyLog d)]
  have ih := eq.same pair
  exact (eq.same eq.setupKeyLogEq).append
    (((eq.same eq.keyHead).append ih).append (eq.same eq.testKeyLogEq))

theorem pairFindStage (ha : Admitted e m a) (hb : Admitted d b a) (he : Entry m a) (hf : Entry b a)
    (eq : Related e d) (data : Shared m b a) (present : a.cache ≠ 0)
    (x : FindEvidence e m a s t i l) (y : FindEvidence d b a s' t' j k) :
    i = j ∧ Paired e d (findStage e a l) (findStage d a k) := by
  obtain ⟨_,_,_,_,vx,hx⟩ := x
  obtain ⟨_,_,_,_,vy,hy⟩ := y
  obtain ⟨pair,idx⟩ := relatedFind ha hb he hf eq data present vx vy
  refine ⟨hx.trans (idx.trans hy.symm),?_⟩
  have head₁ : findLog e l = [quiet e (findPC e),branchEvent e (findPC e) e.layout.find] ++ l := rfl
  have head₂ : findLog d k = [quiet d (findPC d),branchEvent d (findPC d) d.layout.find] ++ k := rfl
  unfold findStage
  rw [head₁,head₂]
  have ih := eq.same pair
  exact (eq.same (eq.probeLogEq a)).append ((eq.same eq.findHead).append ih)

end Lantern.Proofs.RISCV64.GetCommitteeCountPerSlot

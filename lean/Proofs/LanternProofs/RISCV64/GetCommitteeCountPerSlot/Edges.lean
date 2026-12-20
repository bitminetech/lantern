import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.RISCV64.GetCommitteeCountPerSlot.ChildSafe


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

theorem safeBranch (ha : Admitted e m a) (i : Nat) (dest : BitVec 64)
    (known : dest = e.layout.seed ∨ dest = e.layout.key ∨ dest = e.layout.find)
    {l : List Event} (body : Safe e a l) :
    Safe e a (quiet e i :: branchEvent e i dest :: l) := by
  suffices Safe e a [quiet e i,branchEvent e i dest] from this.join body
  apply localSafe
  · intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl <;> exact depthFrame ha
  · simp [All,branchEvent,quiet,row]
  · intro c hc
    have eq : c = e.env.calleeName dest := List.mem_singleton.mp hc
    rw [eq]
    apply named
    tauto

theorem SeedEvidence.safe (ha : Admitted e m a) (he : Entry m a)
    {l : List Event} (h : SeedEvidence e m a s t l) :
    Safe e a (seedStage e l) := by
  obtain ⟨u₀,d,u₁,f,visit⟩ := h
  have edge : Safe e a (seedLog e l) :=
    safeBranch ha (seedPC e) _ (.inl rfl) (visit.receipt.safe ha)
  exact ((safeSetupSeed ha he).join edge).join (safeTestSeed ha he)

theorem KeyEvidence.safe (ha : Admitted e m a) (he : Entry m a)
    {l : List Event} (h : KeyEvidence e m a s t l) :
    Safe e a (keyStage e l) := by
  obtain ⟨u₀,d,u₁,f,visit⟩ := h
  have edge : Safe e a (keyLog e l) :=
    safeBranch ha (keyPC e) _ (.inr (.inl rfl)) (visit.receipt.safe ha he)
  exact ((safeSetupKey ha he).join edge).join (safeTestKey ha he)

theorem FindEvidence.safe (ha : Admitted e m a) (he : Entry m a) (hc : Cache m a)
    {l : List Event} (h : FindEvidence e m a s t i l) :
    Safe e a (findStage e a l) := by
  obtain ⟨u₀,d,u₁,f,visit,_⟩ := h
  have edge : Safe e a (findLog e l) :=
    safeBranch ha (findPC e) _ (.inr (.inr rfl)) (visit.receipt.safe ha hc)
  exact (safeProbe ha he hc).join edge

end Lantern.Proofs.RISCV64.GetCommitteeCountPerSlot

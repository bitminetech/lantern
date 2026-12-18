import LanternProofs.RISCV64.ConsolidationUpdate.Safe

noncomputable section
namespace Lantern.Proofs.RISCV64.ConsolidationUpdate

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ChurnUpdate
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.ChurnUpdate

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Mode}

theorem beforeSafe (ha : admitted e m a)  {l : Site} (hl : Layout e a l) : Safe e a (before e a) := by
  apply localSafe ha
  · intro x hx
    simp only [before,opening,prep,quiet,rwEvent,row,linkEvent,List.cons_append,
      List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact Or.inl rfl | exact Or.inr rfl
  · intro x hx
    simp only [before,opening,prep,quiet,rwEvent,row,linkEvent,List.flatMap_cons,List.flatMap_nil,List.cons_append,
      List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl
    · exact onStack ha true 48 (by decide)
    · exact onStack ha true 0 (by decide)
    · exact onStack ha true 8 (by decide)
    · exact onStack ha true 16 (by decide)
    · exact onStack ha true 24 (by decide)

  · change ∀ c ∈ [e.calleeName (target e a)], c ∈ (spec .consolidation).callees
    rw [hl.name]
    unfold label
    split <;> simp [spec]

theorem recoverSafe (ha : admitted e m a)   : Safe e a (recover e) := by
  apply localSafe ha
  · intro x hx
    simp only [recover,opening,prep,quiet,rwEvent,row,linkEvent,List.cons_append,
      List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl
    all_goals first | exact Or.inl rfl | exact Or.inr rfl
  · intro x hx
    simp only [recover,opening,prep,quiet,rwEvent,row,linkEvent,List.flatMap_cons,List.flatMap_nil,List.cons_append,
      List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl
    · exact onStack ha false 48 (by decide)
  · change ∀ c ∈ ([] : List String), c ∈ (spec .consolidation).callees
    simp

theorem badSafe (ha : admitted e m a) (he : Entry .consolidation m a)  : Safe e a (badLog e a) := by
  apply localSafe ha
  · intro x hx
    simp only [badLog,opening,prep,quiet,rwEvent,row,linkEvent,List.cons_append,
      List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl
    all_goals exact Or.inr rfl
  · intro x hx
    simp only [badLog,opening,prep,quiet,rwEvent,row,linkEvent,List.flatMap_cons,List.flatMap_nil,List.cons_append,
      List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl
    · exact writePerm he.verdictFit (fun _ h => .inr (.inr h))
  · change ∀ c ∈ ([] : List String), c ∈ (spec .consolidation).callees
    simp

theorem okSafe (ha : admitted e m a) (he : Entry .consolidation m a)  : Safe e a (okLog e a) := by
  have fq := queueFit he
  unfold Fits at fq
  apply localSafe ha
  · intro x hx
    simp only [okLog,opening,prep,quiet,rwEvent,row,linkEvent,List.cons_append,
      List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals exact Or.inr rfl
  · intro x hx
    simp only [okLog,opening,prep,quiet,rwEvent,row,linkEvent,List.flatMap_cons,List.flatMap_nil,List.cons_append,
      List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl
    · exact onStack ha false 16 (by decide)
    · exact writePerm (by unfold Fits;omega) (fun _ h => .inl (by unfold Within at *;omega))
    · exact writePerm (by unfold Fits;omega) (fun _ h => .inl (by unfold Within at *;omega))
    · exact writePerm (outFit he) (fun _ h => .inr (.inl h))
    · exact writePerm he.verdictFit (fun _ h => .inr (.inr h))
  · change ∀ c ∈ ([] : List String), c ∈ (spec .consolidation).callees
    simp

theorem queueSafe (ha : admitted e m a) (he : Entry .consolidation m a)  : Safe e a (queueLog e a) := by
  have fq := queueFit he
  unfold Fits at fq
  apply localSafe ha
  · intro x hx
    simp only [queueLog,opening,prep,quiet,rwEvent,row,linkEvent,List.cons_append,
      List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl
    all_goals exact Or.inr rfl
  · intro x hx
    simp only [queueLog,opening,prep,quiet,rwEvent,row,linkEvent,List.flatMap_cons,List.flatMap_nil,List.cons_append,
      List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl
    · exact readPerm (by unfold Fits;omega) (fun _ h => .inl (queueIn he (by unfold Within at *;omega)))
    · exact readPerm (by unfold Fits;omega) (fun _ h => .inl (queueIn he (by unfold Within at *;omega)))
  · change ∀ c ∈ ([] : List String), c ∈ (spec .consolidation).callees
    simp

theorem readSafe (ha : admitted e m a) (he : Entry .consolidation m a)  : Safe e a (readLog e a) := by
  have hf := stateFit he
  have hs := slotInside he
  unfold Fits at hf
  apply localSafe ha
  · intro x hx
    simp only [readLog,opening,prep,quiet,rwEvent,row,linkEvent,List.cons_append,
      List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl
    all_goals exact Or.inr rfl
  · intro x hx
    simp only [readLog,opening,prep,quiet,rwEvent,row,linkEvent,List.flatMap_cons,List.flatMap_nil,List.cons_append,
      List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl
    · exact onStack ha false 0 (by decide)
    · exact onStack ha false 8 (by decide)
    · exact readPerm he.amountFit fun _ h => .inr (.inr (.inr h))
    · exact onStack ha false 32 (by decide)
    · exact readPerm (by unfold Fits;omega) (fun _ => slotRead he)
  · change ∀ c ∈ ([] : List String), c ∈ (spec .consolidation).callees
    simp

end Lantern.Proofs.RISCV64.ConsolidationUpdate

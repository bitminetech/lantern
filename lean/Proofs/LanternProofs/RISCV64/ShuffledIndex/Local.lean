import LanternProofs.RISCV64.ShuffledIndex.Safe
import LanternProofs.RISCV64.ShuffledIndex.Trace

noncomputable section
namespace Lantern.Proofs.RISCV64.ShuffledIndex

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ShuffledIndex
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.RISCV64.lantern_sha256_short (shaOffset CodeLoaded shaAddress)

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


theorem seedPerm (he : Entry m a) (i : Nat) (hi : i+8 ≤ 32) :
    Permitted e a ⟨false,addr (a.seed + i),8⟩ := by
  apply readPerm
  · have := he.seedFit;unfold Fits at *;omega
  · intro q hq
    exact .inr (.inr (.inl (by unfold Within at *;omega)))

theorem bytePerm (ha : admitted e m a) (p : Nat) :
    Permitted e a ⟨false,addr (low e+40+p%256/8),1⟩ := by
  intro q hq ns
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  rw [Nat.add_assoc] at ns
  have lim : 40+p%256/8+1 ≤ 176 := by omega
  exact (ns (localByte ha lim (ForkDataRoot.byteIn (localFit ha lim) (List.mem_range.mp hj)))).elim

theorem prefixSafe (he : Entry m a) (ha : admitted e m a)  : Safe e a (prefixEvents e a) := by
  apply localSafe ha
  · intro x hx
    simp only [prefixEvents,opening,linkEvent,quiet,rwEvent,row,List.flatMap_cons,List.flatMap_nil,
      List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact Or.inl rfl | exact Or.inr rfl
  · intro x hx
    simp only [prefixEvents,opening,linkEvent,quiet,rwEvent,row,List.flatMap_cons,List.flatMap_nil,
      List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact onStack ha true 80 (by decide)
    · exact onStack ha true 88 (by decide)
    · exact onStack ha true 96 (by decide)
    · exact onStack ha true 104 (by decide)
    · exact onStack ha true 112 (by decide)
    · exact onStack ha true 120 (by decide)
    · exact onStack ha true 128 (by decide)
    · exact onStack ha true 136 (by decide)
    · exact onStack ha true 144 (by decide)
    · exact onStack ha true 152 (by decide)
    · exact onStack ha true 160 (by decide)
    · exact readPerm he.indexFit (fun _ h => .inl h)
    · exact readPerm he.countFit (fun _ h => .inr (.inl h))
  · change ∀ c ∈ ([] : List String), c ∈ spec.callees
    simp

theorem seedSafe (he : Entry m a) (ha : admitted e m a)  : Safe e a (seedEvents e a) := by
  apply localSafe ha
  · intro x hx
    simp only [seedEvents,linkEvent,quiet,rwEvent,row,List.flatMap_cons,List.flatMap_nil,
      List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals exact Or.inr rfl
  · intro x hx
    simp only [seedEvents,linkEvent,quiet,rwEvent,row,List.flatMap_cons,List.flatMap_nil,
      List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact seedPerm he 0 (by decide)
    · exact seedPerm he 8 (by decide)
    · exact onStack ha true 0 (by decide)
    · exact onStack ha true 8 (by decide)
    · exact seedPerm he 16 (by decide)
    · exact seedPerm he 24 (by decide)
    · exact onStack ha true 16 (by decide)
    · exact onStack ha true 24 (by decide)
  · change ∀ c ∈ ([] : List String), c ∈ spec.callees
    simp

theorem errorSafe (_he : Entry m a) (ha : admitted e m a)  : Safe e a (errorEvents e) := by
  apply localSafe ha
  · intro x hx
    simp only [errorEvents,popBad,linkEvent,quiet,rwEvent,row,List.flatMap_cons,List.flatMap_nil,
      List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact Or.inl rfl | exact Or.inr rfl
  · intro x hx
    simp only [errorEvents,popBad,linkEvent,quiet,rwEvent,row,List.flatMap_cons,List.flatMap_nil,
      List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact onStack ha false 80 (by decide)
    · exact onStack ha false 88 (by decide)
    · exact onStack ha false 96 (by decide)
    · exact onStack ha false 104 (by decide)
    · exact onStack ha false 112 (by decide)
    · exact onStack ha false 120 (by decide)
    · exact onStack ha false 128 (by decide)
    · exact onStack ha false 136 (by decide)
    · exact onStack ha false 144 (by decide)
    · exact onStack ha false 152 (by decide)
    · exact onStack ha false 160 (by decide)
  · change ∀ c ∈ ([] : List String), c ∈ spec.callees
    simp

theorem endingSafe (he : Entry m a) (ha : admitted e m a)  : Safe e a (ending e a) := by
  apply localSafe ha
  · intro x hx
    simp only [ending,outputEvents,popOK,linkEvent,quiet,rwEvent,row,List.flatMap_cons,List.flatMap_nil,
      List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact Or.inl rfl | exact Or.inr rfl
  · intro x hx
    simp only [ending,outputEvents,popOK,linkEvent,quiet,rwEvent,row,List.flatMap_cons,List.flatMap_nil,
      List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact writePerm he
    · exact onStack ha false 80 (by decide)
    · exact onStack ha false 88 (by decide)
    · exact onStack ha false 96 (by decide)
    · exact onStack ha false 104 (by decide)
    · exact onStack ha false 112 (by decide)
    · exact onStack ha false 120 (by decide)
    · exact onStack ha false 128 (by decide)
    · exact onStack ha false 136 (by decide)
    · exact onStack ha false 144 (by decide)
    · exact onStack ha false 152 (by decide)
    · exact onStack ha false 160 (by decide)
  · change ∀ c ∈ ([] : List String), c ∈ spec.callees
    simp

theorem prepareSafe (_he : Entry m a) (ha : admitted e m a) (i : Nat) : Safe e a (prepareEvents e i ++ setupEvents e (i+16)) := by
  apply localSafe ha
  · intro x hx
    simp only [prepareEvents,setupEvents,linkEvent,quiet,rwEvent,row,List.flatMap_cons,List.flatMap_nil,
      List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact Or.inr rfl | (simp only [atSP];split <;> simp)
  · intro x hx
    simp only [prepareEvents,setupEvents,linkEvent,quiet,rwEvent,row,List.flatMap_cons,List.flatMap_nil,
      List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl
    · exact onStack ha true 32 (by decide)
    · exact onStack ha true 72 (by decide)
  · change ∀ c ∈ [e.calleeName e.base], c ∈ spec.callees
    rw [callName ha];decide

theorem reduceSafe (_he : Entry m a) (ha : admitted e m a)  : Safe e a (reduceEvents e) := by
  apply localSafe ha
  · intro x hx
    simp only [reduceEvents,linkEvent,quiet,rwEvent,row,List.flatMap_cons,List.flatMap_nil,
      List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl
    all_goals exact Or.inr rfl
  · intro x hx
    simp only [reduceEvents,linkEvent,quiet,rwEvent,row,List.flatMap_cons,List.flatMap_nil,
      List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl
    · exact onStack ha false 40 (by decide)
  · change ∀ c ∈ ([] : List String), c ∈ spec.callees
    simp

theorem byteSafe (_he : Entry m a) (ha : admitted e m a) (p : Nat) : Safe e a (byteEvents e p) := by
  apply localSafe ha
  · intro x hx
    simp only [byteEvents,linkEvent,quiet,rwEvent,row,List.flatMap_cons,List.flatMap_nil,
      List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals exact Or.inr rfl
  · intro x hx
    simp only [byteEvents,linkEvent,quiet,rwEvent,row,List.flatMap_cons,List.flatMap_nil,
      List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl
    · exact bytePerm ha p
  · change ∀ c ∈ ([] : List String), c ∈ spec.callees
    simp

end Lantern.Proofs.RISCV64.ShuffledIndex

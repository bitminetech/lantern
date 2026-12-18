import LanternProofs.ShuffledPermutationHeaders
import LanternProofs.RISCV64.ShuffledPermutation.Safe

noncomputable section
namespace Lantern.Proofs.RISCV64.ShuffledPermutation

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ShuffledPermutation
open Lantern.Reference.ShuffledIndex (rounds roundBound prefixIndex prefixBound seedAt Seed inside rootExt)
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
    exact .inr (.inl (by unfold Within at *;omega))


theorem outPerm {k : Nat} (l : Layout m a n) (hi : k+8 ≤ 24+8*n) :
    Permitted e a ⟨true,addr (a.out+k),8⟩ := by
  intro q hq _
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  exact Or.inr (l.outRange hi (ForkDataRoot.byteIn (l.outFit hi) (List.mem_range.mp hj)))

theorem slotPerm (l : Layout m a n) (hk : k < n) (w : Bool) :
    Permitted e a ⟨w,addr (slot a k),8⟩ := by
  intro q hq _
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  have h := l.slotRange hk (ForkDataRoot.byteIn (l.slotFit hk) (List.mem_range.mp hj))
  cases w
  · exact Or.inr (Or.inr h)
  · exact Or.inr h

theorem bytePerm (l : Layout m a n) (hp : p < n) :
    Permitted e a ⟨false,addr (a.work+8+p/8),1⟩ := by
  intro q hq _
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  have : j = 0 := by have : j < 1 := List.mem_range.mp hj;omega
  subst j
  exact Or.inr (Or.inl (by simpa using (byteRange l hp).2))

theorem prefixSafe (he : Entry m a) (ha : admitted e m a)  : Safe e a (prefixEvents e a) := by
  apply localSafe ha
  · intro x hx
    simp only [prefixEvents,opening,linkEvent,quiet,rwEvent,row,List.flatMap_cons,List.flatMap_nil,
      List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact Or.inl rfl | exact Or.inr rfl
  · intro x hx
    simp only [prefixEvents,opening,linkEvent,quiet,rwEvent,row,List.flatMap_cons,List.flatMap_nil,
      List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
    · exact readPerm he.countFit (fun _ h => .inl h)
  · change ∀ c ∈ ([] : List String), c ∈ spec.callees
    simp

theorem seedSafe (he : Entry m a) (ha : admitted e m a)  : Safe e a (seedEvents e a) := by
  apply localSafe ha
  · intro x hx
    simp only [seedEvents,linkEvent,quiet,rwEvent,row,List.flatMap_cons,List.flatMap_nil,
      List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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

theorem badSafe (_he : Entry m a) (ha : admitted e m a)  : Safe e a (rejectBadEvents e) := by
  apply localSafe ha
  · intro x hx
    simp only [rejectBadEvents,popBad,linkEvent,quiet,rwEvent,row,List.flatMap_cons,List.flatMap_nil,
      List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact Or.inl rfl | exact Or.inr rfl
  · intro x hx
    simp only [rejectBadEvents,popBad,linkEvent,quiet,rwEvent,row,List.flatMap_cons,List.flatMap_nil,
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

theorem shortSafe (_he : Entry m a) (ha : admitted e m a)  : Safe e a (rejectShortEvents e) := by
  apply localSafe ha
  · intro x hx
    simp only [rejectShortEvents,popShort,linkEvent,quiet,rwEvent,row,List.flatMap_cons,List.flatMap_nil,
      List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact Or.inl rfl | exact Or.inr rfl
  · intro x hx
    simp only [rejectShortEvents,popShort,linkEvent,quiet,rwEvent,row,List.flatMap_cons,List.flatMap_nil,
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

theorem doneSafe (_he : Entry m a) (ha : admitted e m a)  : Safe e a (doneEvents e) := by
  apply localSafe ha
  · intro x hx
    simp only [doneEvents,popOK,linkEvent,quiet,rwEvent,row,List.flatMap_cons,List.flatMap_nil,
      List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact Or.inl rfl | exact Or.inr rfl
  · intro x hx
    simp only [doneEvents,popOK,linkEvent,quiet,rwEvent,row,List.flatMap_cons,List.flatMap_nil,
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

theorem workSafe (he : Entry m a) (ha : admitted e m a)  : Safe e a (checkWorkLog e a) := by
  apply localSafe ha
  · intro x hx
    simp only [checkWorkLog,linkEvent,quiet,rwEvent,row,List.flatMap_cons,List.flatMap_nil,
      List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl
    all_goals exact Or.inr rfl
  · intro x hx
    simp only [checkWorkLog,linkEvent,quiet,rwEvent,row,List.flatMap_cons,List.flatMap_nil,
      List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl
    · exact readPerm (by have := he.workFit;have := he.workHeader;unfold Fits at *;omega) (fun _ h => .inr (.inr (.inl h)))
  · change ∀ c ∈ ([] : List String), c ∈ spec.callees
    simp

theorem outSafe (he : Entry m a) (ha : admitted e m a)  : Safe e a (checkOutLog e a) := by
  apply localSafe ha
  · intro x hx
    simp only [checkOutLog,linkEvent,quiet,rwEvent,row,List.flatMap_cons,List.flatMap_nil,
      List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl
    all_goals exact Or.inr rfl
  · intro x hx
    simp only [checkOutLog,linkEvent,quiet,rwEvent,row,List.flatMap_cons,List.flatMap_nil,
      List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl
    · exact readPerm (by have := he.outFit;have := he.outHeader;unfold Fits at *;omega) (fun _ h => .inr (.inr (.inr h)))
  · change ∀ c ∈ ([] : List String), c ∈ spec.callees
    simp

theorem headSafe (_he : Entry m a) (ha : admitted e m a) (l : Layout m a n) : Safe e a (metadata e a) := by
  apply localSafe ha
  · intro x hx
    simp only [metadata,linkEvent,quiet,rwEvent,row,List.flatMap_cons,List.flatMap_nil,
      List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl
    all_goals exact Or.inr rfl
  · intro x hx
    simp only [metadata,linkEvent,quiet,rwEvent,row,List.flatMap_cons,List.flatMap_nil,
      List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl
    · exact outPerm l (by omega)
    · exact outPerm l (by omega)
  · change ∀ c ∈ ([] : List String), c ∈ spec.callees
    simp

theorem initSafe (_he : Entry m a) (ha : admitted e m a) (l : Layout m a n) (hk : k < n) : Safe e a (initEvents e a k) := by
  apply localSafe ha
  · intro x hx
    simp only [initEvents,linkEvent,quiet,rwEvent,row,List.flatMap_cons,List.flatMap_nil,
      List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl
    all_goals exact Or.inr rfl
  · intro x hx
    simp only [initEvents,linkEvent,quiet,rwEvent,row,List.flatMap_cons,List.flatMap_nil,
      List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl
    · exact slotPerm l hk true
  · change ∀ c ∈ ([] : List String), c ∈ spec.callees
    simp

theorem prepareSafe (_he : Entry m a) (ha : admitted e m a) (i : Nat) : Safe e a (prepareEvents e i) := by
  apply localSafe ha
  · intro x hx
    simp only [prepareEvents,linkEvent,quiet,rwEvent,row,List.flatMap_cons,List.flatMap_nil,
      List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl
    all_goals simp only [atSP];split <;> simp
  · intro x hx
    simp only [prepareEvents,linkEvent,quiet,rwEvent,row,List.flatMap_cons,List.flatMap_nil,
      List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl
    · exact onStack ha true 32 (by decide)
    · exact onStack ha true 72 (by decide)
  · change ∀ c ∈ ([] : List String), c ∈ spec.callees
    simp

theorem setupSafe (_he : Entry m a) (ha : admitted e m a) (i : Nat) : Safe e a (setupEvents e i) := by
  apply localSafe ha
  · intro x hx
    simp only [setupEvents,linkEvent,quiet,rwEvent,row,List.flatMap_cons,List.flatMap_nil,
      List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl
    all_goals first | exact Or.inr rfl | (simp only [atSP];split <;> simp)
  · intro x hx
    simp only [setupEvents,linkEvent,quiet,rwEvent,row,List.flatMap_cons,List.flatMap_nil,
      List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
  · change ∀ c ∈ [e.calleeName e.base], c ∈ spec.callees
    rw [callName ha];decide

theorem reduceSafe (_he : Entry m a) (ha : admitted e m a)  : Safe e a (reduceEvents e) := by
  apply localSafe ha
  · intro x hx
    simp only [reduceEvents,linkEvent,quiet,rwEvent,row,List.flatMap_cons,List.flatMap_nil,
      List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl
    all_goals exact Or.inr rfl
  · intro x hx
    simp only [reduceEvents,linkEvent,quiet,rwEvent,row,List.flatMap_cons,List.flatMap_nil,
      List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl
    · exact onStack ha false 40 (by decide)
  · change ∀ c ∈ ([] : List String), c ∈ spec.callees
    simp

theorem firstSafe (_he : Entry m a) (ha : admitted e m a) (l : Layout m a n) (hk : k < n) : Safe e a (firstLoad e a k) := by
  apply localSafe ha
  · intro x hx
    simp only [firstLoad,linkEvent,quiet,rwEvent,row,List.flatMap_cons,List.flatMap_nil,
      List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl
    all_goals exact Or.inr rfl
  · intro x hx
    simp only [firstLoad,linkEvent,quiet,rwEvent,row,List.flatMap_cons,List.flatMap_nil,
      List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl
    · exact slotPerm l hk false
  · change ∀ c ∈ ([] : List String), c ∈ spec.callees
    simp

theorem writeSafe (_he : Entry m a) (ha : admitted e m a) (l : Layout m a n) (hk : k < n) : Safe e a (writeLog e a k) := by
  apply localSafe ha
  · intro x hx
    simp only [writeLog,linkEvent,quiet,rwEvent,row,List.flatMap_cons,List.flatMap_nil,
      List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl
    all_goals exact Or.inr rfl
  · intro x hx
    simp only [writeLog,linkEvent,quiet,rwEvent,row,List.flatMap_cons,List.flatMap_nil,
      List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl
    · exact slotPerm l hk true
  · change ∀ c ∈ ([] : List String), c ∈ spec.callees
    simp

theorem byteSafe (_he : Entry m a) (ha : admitted e m a) (l : Layout m a n) (hp : p < n) : Safe e a (byteEvents e a p) := by
  apply localSafe ha
  · intro x hx
    simp only [byteEvents,linkEvent,quiet,rwEvent,row,List.flatMap_cons,List.flatMap_nil,
      List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals exact Or.inr rfl
  · intro x hx
    simp only [byteEvents,linkEvent,quiet,rwEvent,row,List.flatMap_cons,List.flatMap_nil,
      List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl
    · exact bytePerm l hp
  · change ∀ c ∈ ([] : List String), c ∈ spec.callees
    simp

end Lantern.Proofs.RISCV64.ShuffledPermutation

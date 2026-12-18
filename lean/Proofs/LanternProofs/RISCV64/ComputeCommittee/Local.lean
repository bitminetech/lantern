import LanternProofs.ComputeCommitteeBounds
import LanternProofs.RISCV64.ComputeCommittee.Run

noncomputable section
namespace Lantern.Proofs.RISCV64.ComputeCommittee

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ComputeCommittee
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



theorem callName (ha : admitted e m a) : e.calleeName (ShuffledIndex.start e) = "lantern_compute_shuffled_index" := by
  have ne : ShuffledIndex.start e ≠ shaAddress e := by
    have small := (ha.1.placed.mp ha.2.placed).noWrap
    have lo := ha.1.space
    have small' : shaOffset e.textBytes < 2^64 := by
      unfold shaOffset Lantern.RISCV64.lantern_sha256_short.shaImageSize;omega
    unfold shaAddress ShuffledIndex.start
    intro eq
    have same : 64#64 = addr (shaOffset e.textBytes) := by bv_omega
    have := congrArg BitVec.toNat same
    rw [show (64#64).toNat = 64 by decide,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small'] at this
    omega
  have nb : ShuffledIndex.start e ≠ e.base := by unfold ShuffledIndex.start;bv_omega
  rw [ha.1.names]
  simp [ne,nb]

theorem preSafe (ha : admitted e m a) (he : Entry m a) : Safe e a (prefixEvents e a) := by
  apply localSafe ha
  · intro x hx
    simp only [prefixEvents,opening,quiet,rwEvent,row,linkEvent,List.flatMap_cons,List.flatMap_nil,List.cons_append,
      List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact Or.inl rfl | exact Or.inr rfl
  · intro x hx
    simp only [prefixEvents,opening,quiet,rwEvent,row,linkEvent,List.flatMap_cons,List.flatMap_nil,List.cons_append,
      List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact onStack ha true 32 (by decide)
    · exact onStack ha true 40 (by decide)
    · exact onStack ha true 48 (by decide)
    · exact onStack ha true 56 (by decide)
    · exact onStack ha true 64 (by decide)
    · exact onStack ha true 72 (by decide)
    · exact onStack ha true 80 (by decide)
    · exact onStack ha true 88 (by decide)
    · exact onStack ha true 96 (by decide)
    · exact onStack ha true 104 (by decide)
    · exact onStack ha true 112 (by decide)
    · exact readPerm he.inputCount (fun _ => he.inputRead)
    · exact onStack ha true 0 (by decide)
    · exact readPerm he.indexFit (fun _ h => .inr (.inr (.inl h)))
    · exact readPerm he.countFit (fun _ h => .inr (.inr (.inr (.inl h))))
  · change ∀ c ∈ ([] : List String), c ∈ spec.callees
    simp

theorem sizeSafe (ha : admitted e m a) (he : Entry m a) : Safe e a (sizeLog e a) := by
  apply localSafe ha
  · intro x hx
    simp only [sizeLog,quiet,rwEvent,row,linkEvent,List.flatMap_cons,List.flatMap_nil,List.cons_append,
      List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl
    all_goals exact Or.inr rfl
  · intro x hx
    simp only [sizeLog,quiet,rwEvent,row,linkEvent,List.flatMap_cons,List.flatMap_nil,List.cons_append,
      List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl
    · exact readPerm (p := a.out) (by have := he.outHeader;have := he.outFit;unfold Fits at *;omega)
        (fun q r => .inr (.inr (.inr (.inr (.inr r)))))
  · change ∀ c ∈ ([] : List String), c ∈ spec.callees
    simp

theorem headerSafe (ha : admitted e m a) (l : Layout m a) : Safe e a (metadata e a) := by
  apply localSafe ha
  · intro x hx
    simp only [metadata,quiet,rwEvent,row,linkEvent,List.flatMap_cons,List.flatMap_nil,List.cons_append,
      List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl
    all_goals exact Or.inr rfl
  · intro x hx
    simp only [metadata,quiet,rwEvent,row,linkEvent,List.flatMap_cons,List.flatMap_nil,List.cons_append,
      List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl
    · exact writePerm (l.outFit (i := 8) (by omega)) (fun _ => l.outRange (by omega))
    · exact writePerm (l.outFit (i := 16) (by omega)) (fun _ => l.outRange (by omega))
  · change ∀ c ∈ ([] : List String), c ∈ spec.callees
    simp

theorem beforeSafe (ha : admitted e m a)  : Safe e a (beforeChild e) := by
  apply localSafe ha
  · intro x hx
    simp only [beforeChild,testEvents,setupEvents,quiet,rwEvent,row,linkEvent,List.flatMap_cons,List.flatMap_nil,List.cons_append,
      List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals exact Or.inr rfl
  · intro x hx
    simp only [beforeChild,testEvents,setupEvents,quiet,rwEvent,row,linkEvent,List.flatMap_cons,List.flatMap_nil,List.cons_append,
      List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl
    · exact onStack ha true 8 (by decide)
  · change ∀ c ∈ [e.calleeName (ShuffledIndex.start e)], c ∈ spec.callees
    rw [callName ha];intro c hc;obtain rfl := List.mem_singleton.mp hc;exact .head _

theorem afterSafe (ha : admitted e m a) (l : Layout m a) (hi : j < width m a) : Safe e a (afterChild e a j (selected m a j)) := by
  apply localSafe ha
  · intro x hx
    simp only [afterChild,loadEvents,writeEvents,quiet,rwEvent,row,linkEvent,List.flatMap_cons,List.flatMap_nil,List.cons_append,
      List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals exact Or.inr rfl
  · intro x hx
    simp only [afterChild,loadEvents,writeEvents,quiet,rwEvent,row,linkEvent,List.flatMap_cons,List.flatMap_nil,List.cons_append,
      List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl
    · exact onStack ha false 16 (by decide)
    · exact readPerm (l.entry.sourceFit (selectedLt l.valid hi)) (fun _ r => (l.entry.sourceRead (selectedLt l.valid hi) r).read)
    · exact writePerm (l.slotFit hi) (fun _ => l.slotRange hi)
  · change ∀ c ∈ ([] : List String), c ∈ spec.callees
    simp

theorem restoreSafe (ha : admitted e m a)  : Safe e a (recover e) := by
  apply localSafe ha
  · intro x hx
    simp only [recover,quiet,rwEvent,row,linkEvent,List.flatMap_cons,List.flatMap_nil,List.cons_append,
      List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact Or.inl rfl | exact Or.inr rfl
  · intro x hx
    simp only [recover,quiet,rwEvent,row,linkEvent,List.flatMap_cons,List.flatMap_nil,List.cons_append,
      List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact onStack ha false 32 (by decide)
    · exact onStack ha false 40 (by decide)
    · exact onStack ha false 48 (by decide)
    · exact onStack ha false 56 (by decide)
    · exact onStack ha false 64 (by decide)
    · exact onStack ha false 72 (by decide)
    · exact onStack ha false 80 (by decide)
    · exact onStack ha false 88 (by decide)
    · exact onStack ha false 96 (by decide)
    · exact onStack ha false 104 (by decide)
    · exact onStack ha false 112 (by decide)
  · change ∀ c ∈ ([] : List String), c ∈ spec.callees
    simp
theorem quietSafe (ha : admitted e m a) (i : Nat) : Safe e a [quiet e i] := by
  apply localSafe ha
  · intro x hx
    obtain rfl := List.mem_singleton.mp hx
    change atSP e i = _ ∨ atSP e i = _
    unfold atSP;split <;> simp
  · change ∀ x ∈ ([] : List DataAccess), Permitted e a x
    simp
  · change ∀ c ∈ ([] : List String), c ∈ spec.callees
    simp
end Lantern.Proofs.RISCV64.ComputeCommittee

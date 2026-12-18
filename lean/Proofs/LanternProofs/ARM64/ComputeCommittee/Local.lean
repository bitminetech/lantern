import LanternProofs.ComputeCommitteeBounds
import LanternProofs.ARM64.ComputeCommittee.Run

namespace Lantern.ARM64.ComputeCommittee

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ComputeCommittee
open Lantern.Reference.ShuffledIndex (rounds roundBound prefixIndex prefixBound seedAt Seed inside rootExt)
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep conditionLo subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3800000
set_option maxRecDepth 16000

open Lantern.Proofs.ARM64.lantern_sha256_short
  (linkedWords linkedArr linkedWords_length shaAddress shaOffset mkEvent fixEnv)
variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p k n : Nat}

open Lantern.ARM64.ForkDataRoot (Stable platform field store)
open Lantern.Reference.ForkDataRoot (Wrote)



variable {j : Nat}

theorem preSafe (ha : admitted e m a) (he : Entry m a) : Safe e a (opening e a) := by
  apply localSafe ha
  · intro x hx
    simp only [opening,front,ev,rd,wr,slots,lastEvent,startEvent,callEvent,List.flatMap_cons,List.flatMap_nil,List.cons_append,
      List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact Or.inl rfl | exact Or.inr rfl
  · intro x hx
    simp only [opening,front,ev,rd,wr,slots,lastEvent,startEvent,callEvent,List.flatMap_cons,List.flatMap_nil,List.cons_append,
      List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact onStack ha true 0 (by decide)
    · exact onStack ha true 8 (by decide)
    · exact onStack ha true 16 (by decide)
    · exact onStack ha true 24 (by decide)
    · exact onStack ha true 32 (by decide)
    · exact onStack ha true 40 (by decide)
    · exact onStack ha true 48 (by decide)
    · exact onStack ha true 56 (by decide)
    · exact onStack ha true 64 (by decide)
    · exact onStack ha true 72 (by decide)
    · exact onStack ha true 80 (by decide)
    · exact onStack ha true 88 (by decide)
    · exact readPerm he.inputCount (fun _ => he.inputRead)
    · exact onStack ha true 96 (by decide)
    · exact readPerm he.indexFit (fun _ h => .inr (.inr (.inl h)))
    · exact readPerm he.countFit (fun _ h => .inr (.inr (.inr (.inl h))))
  · change ∀ c ∈ ([] : List String), c ∈ spec.callees
    simp

theorem sizeSafe (ha : admitted e m a) (he : Entry m a) : Safe e a (sizeLog e a) := by
  apply localSafe ha
  · intro x hx
    simp only [sizeLog,ev,rd,wr,slots,lastEvent,startEvent,callEvent,List.flatMap_cons,List.flatMap_nil,List.cons_append,
      List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals exact Or.inr rfl
  · intro x hx
    simp only [sizeLog,ev,rd,wr,slots,lastEvent,startEvent,callEvent,List.flatMap_cons,List.flatMap_nil,List.cons_append,
      List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl
    · exact readPerm (p := a.out) (by have := he.outHeader;have := he.outFit;unfold Fits at *;omega)
        (fun q r => .inr (.inr (.inr (.inr (.inr r)))))
  · change ∀ c ∈ ([] : List String), c ∈ spec.callees
    simp

theorem headerSafe (ha : admitted e m a) (l : Layout m a) : Safe e a (metadata e a) := by
  apply localSafe ha
  · intro x hx
    simp only [metadata,ev,rd,wr,slots,lastEvent,startEvent,callEvent,List.flatMap_cons,List.flatMap_nil,List.cons_append,
      List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl
    all_goals exact Or.inr rfl
  · intro x hx
    simp only [metadata,ev,rd,wr,slots,lastEvent,startEvent,callEvent,List.flatMap_cons,List.flatMap_nil,List.cons_append,
      List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl
    · exact writePerm (l.outFit (i := 8) (by omega)) (fun _ => l.outRange (by omega))
    · exact writePerm (l.outFit (i := 16) (by omega)) (fun _ => l.outRange (by omega))
  · change ∀ c ∈ ([] : List String), c ∈ spec.callees
    simp

theorem beforeSafe (ha : admitted e m a)  : Safe e a (beforeChild e) := by
  apply localSafe ha
  · intro x hx
    simp only [beforeChild,testEvents,setupEvents,ev,rd,wr,slots,lastEvent,startEvent,callEvent,List.flatMap_cons,List.flatMap_nil,List.cons_append,
      List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals exact Or.inr rfl
  · intro x hx
    simp only [beforeChild,testEvents,setupEvents,ev,rd,wr,slots,lastEvent,startEvent,callEvent,List.flatMap_cons,List.flatMap_nil,List.cons_append,
      List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl
    · exact onStack ha true 104 (by decide)
  · change ∀ c ∈ [e.calleeName (ShuffledIndex.startPC e)], c ∈ spec.callees
    rw [ha.1.call];intro c hc;obtain rfl := List.mem_singleton.mp hc;exact .head _

theorem afterSafe (ha : admitted e m a) (l : Layout m a) (hi : j < width m a) : Safe e a (afterChild e a j (selected m a j)) := by
  apply localSafe ha
  · intro x hx
    simp only [afterChild,loadEvents,writeEvents,ev,rd,wr,slots,lastEvent,startEvent,callEvent,List.flatMap_cons,List.flatMap_nil,List.cons_append,
      List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals exact Or.inr rfl
  · intro x hx
    simp only [afterChild,loadEvents,writeEvents,ev,rd,wr,slots,lastEvent,startEvent,callEvent,List.flatMap_cons,List.flatMap_nil,List.cons_append,
      List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl
    · exact onStack ha false 112 (by decide)
    · exact readPerm (l.entry.sourceFit (selectedLt l.valid hi)) (fun _ r => (l.entry.sourceRead (selectedLt l.valid hi) r).read)
    · exact writePerm (l.slotFit hi) (fun _ => l.slotRange hi)
  · change ∀ c ∈ ([] : List String), c ∈ spec.callees
    simp

theorem restoreSafe (ha : admitted e m a)  : Safe e a (recover e) := by
  apply localSafe ha
  · intro x hx
    simp only [recover,back,ev,rd,wr,slots,lastEvent,startEvent,callEvent,List.flatMap_cons,List.flatMap_nil,List.cons_append,
      List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact Or.inl rfl | exact Or.inr rfl
  · intro x hx
    simp only [recover,back,ev,rd,wr,slots,lastEvent,startEvent,callEvent,List.flatMap_cons,List.flatMap_nil,List.cons_append,
      List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact onStack ha false 80 (by decide)
    · exact onStack ha false 88 (by decide)
    · exact onStack ha false 64 (by decide)
    · exact onStack ha false 72 (by decide)
    · exact onStack ha false 48 (by decide)
    · exact onStack ha false 56 (by decide)
    · exact onStack ha false 32 (by decide)
    · exact onStack ha false 40 (by decide)
    · exact onStack ha false 16 (by decide)
    · exact onStack ha false 24 (by decide)
    · exact onStack ha false 0 (by decide)
    · exact onStack ha false 8 (by decide)
  · change ∀ c ∈ ([] : List String), c ∈ spec.callees
    simp

theorem quietSafe (ha : admitted e m a) (i : Nat) : Safe e a [ev e i] := by
  apply localSafe ha
  · intro x hx;obtain rfl := List.mem_singleton.mp hx;exact Or.inr rfl
  · simp [ev]
  · change ∀ c ∈ ([] : List String), c ∈ spec.callees
    simp

end Lantern.ARM64.ComputeCommittee

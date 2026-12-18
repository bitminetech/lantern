import LanternProofs.ARM64.ShuffledIndex.Trace
import LanternProofs.ARM64.ShuffledIndex.Safe

namespace Lantern.ARM64.ShuffledIndex

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ShuffledIndex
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

theorem shortSafe (ha : admitted e m a) (he : Entry m a) :
    Safe e a (shortGuard e a) := by
  apply localSafe ha
  · intro x hx
    simp only [shortGuard,longGuard,seedCopy,initial,front,seedEvents,preparations,ending,outputLog,
      closing,recover,back,finishRound,byteLog,pivotEvents,ev,callEvent,startEvent,lastEvent,slots,rd,wr,
      List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact Or.inl rfl | exact Or.inr rfl
  · intro x hx
    simp only [shortGuard,longGuard,seedCopy,initial,front,seedEvents,preparations,ending,outputLog,
      closing,recover,back,finishRound,byteLog,pivotEvents,ev,callEvent,startEvent,lastEvent,slots,rd,wr,
      List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
    · exact readPerm he.indexFit (fun _ h => .inl h)
    · exact readPerm he.countFit (fun _ h => .inr (.inl h))
  · change ∀ c ∈ ([] : List String), c ∈ spec.callees
    simp

theorem extraSafe (ha : admitted e m a)  :
    Safe e a ([ev e 12,ev e 13,ev e 14]) := by
  apply localSafe ha
  · intro x hx
    simp only [shortGuard,longGuard,seedCopy,initial,front,seedEvents,preparations,ending,outputLog,
      closing,recover,back,finishRound,byteLog,pivotEvents,ev,callEvent,startEvent,lastEvent,slots,rd,wr,
      List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl
    all_goals exact Or.inr rfl
  · change ∀ x ∈ ([] : List DataAccess), Permitted e a x
    simp
  · change ∀ c ∈ ([] : List String), c ∈ spec.callees
    simp

theorem seedSafe (ha : admitted e m a) (he : Entry m a) :
    Safe e a (seedCopy e a) := by
  apply localSafe ha
  · intro x hx
    simp only [shortGuard,longGuard,seedCopy,initial,front,seedEvents,preparations,ending,outputLog,
      closing,recover,back,finishRound,byteLog,pivotEvents,ev,callEvent,startEvent,lastEvent,slots,rd,wr,
      List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals exact Or.inr rfl
  · intro x hx
    simp only [shortGuard,longGuard,seedCopy,initial,front,seedEvents,preparations,ending,outputLog,
      closing,recover,back,finishRound,byteLog,pivotEvents,ev,callEvent,startEvent,lastEvent,slots,rd,wr,
      List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact seedPerm he 0 (by decide)
    · exact seedPerm he 8 (by decide)
    · exact onStack ha true 96 (by decide)
    · exact onStack ha true 104 (by decide)
    · exact seedPerm he 16 (by decide)
    · exact seedPerm he 24 (by decide)
    · exact onStack ha true 112 (by decide)
    · exact onStack ha true 120 (by decide)
  · change ∀ c ∈ ([] : List String), c ∈ spec.callees
    simp

theorem prepSafe (ha : admitted e m a) (i : Nat) :
    Safe e a (preparations e i) := by
  apply localSafe ha
  · intro x hx
    simp only [shortGuard,longGuard,seedCopy,initial,front,seedEvents,preparations,ending,outputLog,
      closing,recover,back,finishRound,byteLog,pivotEvents,ev,callEvent,startEvent,lastEvent,slots,rd,wr,
      List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals exact Or.inr rfl
  · intro x hx
    simp only [shortGuard,longGuard,seedCopy,initial,front,seedEvents,preparations,ending,outputLog,
      closing,recover,back,finishRound,byteLog,pivotEvents,ev,callEvent,startEvent,lastEvent,slots,rd,wr,
      List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl
    · exact onStack ha true 128 (by decide)
    · exact onStack ha true 168 (by decide)
  · change ∀ c ∈ [e.calleeName e.base], c ∈ spec.callees
    rw [ha.1.call];intro c hc;obtain rfl := List.mem_singleton.mp hc;exact .head _

theorem roundsSafe (ha : admitted e m a)  :
    Safe e a ([ev e 21,ev e 22]) := by
  apply localSafe ha
  · intro x hx
    simp only [shortGuard,longGuard,seedCopy,initial,front,seedEvents,preparations,ending,outputLog,
      closing,recover,back,finishRound,byteLog,pivotEvents,ev,callEvent,startEvent,lastEvent,slots,rd,wr,
      List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl
    all_goals exact Or.inr rfl
  · change ∀ x ∈ ([] : List DataAccess), Permitted e a x
    simp
  · change ∀ c ∈ ([] : List String), c ∈ spec.callees
    simp

theorem pivotSafe (ha : admitted e m a)  :
    Safe e a (pivotEvents e) := by
  apply localSafe ha
  · intro x hx
    simp only [shortGuard,longGuard,seedCopy,initial,front,seedEvents,preparations,ending,outputLog,
      closing,recover,back,finishRound,byteLog,pivotEvents,ev,callEvent,startEvent,lastEvent,slots,rd,wr,
      List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl
    all_goals exact Or.inr rfl
  · intro x hx
    simp only [shortGuard,longGuard,seedCopy,initial,front,seedEvents,preparations,ending,outputLog,
      closing,recover,back,finishRound,byteLog,pivotEvents,ev,callEvent,startEvent,lastEvent,slots,rd,wr,
      List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl
    · exact onStack ha false 136 (by decide)
  · change ∀ c ∈ ([] : List String), c ∈ spec.callees
    simp

theorem finishSafe (ha : admitted e m a) (p : Nat) :
    Safe e a (finishRound e p) := by
  apply localSafe ha
  · intro x hx
    simp only [shortGuard,longGuard,seedCopy,initial,front,seedEvents,preparations,ending,outputLog,
      closing,recover,back,finishRound,byteLog,pivotEvents,ev,callEvent,startEvent,lastEvent,slots,rd,wr,
      List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals exact Or.inr rfl
  · intro x hx
    simp only [shortGuard,longGuard,seedCopy,initial,front,seedEvents,preparations,ending,outputLog,
      closing,recover,back,finishRound,byteLog,pivotEvents,ev,callEvent,startEvent,lastEvent,slots,rd,wr,
      List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl
    · exact onByte ha p
  · change ∀ c ∈ ([] : List String), c ∈ spec.callees
    simp

theorem closeSafe (ha : admitted e m a) (failed : Bool) :
    Safe e a (closing failed e) := by
  apply localSafe ha
  · intro x hx
    simp only [shortGuard,longGuard,seedCopy,initial,front,seedEvents,preparations,ending,outputLog,
      closing,recover,back,finishRound,byteLog,pivotEvents,ev,callEvent,startEvent,lastEvent,slots,rd,wr,
      List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact Or.inl rfl | exact Or.inr rfl
  · intro x hx
    simp only [shortGuard,longGuard,seedCopy,initial,front,seedEvents,preparations,ending,outputLog,
      closing,recover,back,finishRound,byteLog,pivotEvents,ev,callEvent,startEvent,lastEvent,slots,rd,wr,
      List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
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

theorem writeSafe (ha : admitted e m a) (he : Entry m a) :
    Safe e a ([ev e 58 (wr a.out 8)]) := by
  apply localSafe ha
  · intro x hx
    simp only [shortGuard,longGuard,seedCopy,initial,front,seedEvents,preparations,ending,outputLog,
      closing,recover,back,finishRound,byteLog,pivotEvents,ev,callEvent,startEvent,lastEvent,slots,rd,wr,
      List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl
    exact Or.inr rfl
  · intro x hx
    simp only [shortGuard,longGuard,seedCopy,initial,front,seedEvents,preparations,ending,outputLog,
      closing,recover,back,finishRound,byteLog,pivotEvents,ev,callEvent,startEvent,lastEvent,slots,rd,wr,
      List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl
    · exact writePerm he
  · change ∀ c ∈ ([] : List String), c ∈ spec.callees
    simp


theorem middleSafe (ha : admitted e m a) (x n p : Nat) : Safe e a (middle e x n p) := by
  unfold middle flipEvents
  split <;> apply Safe.join (Safe.join (Safe.join (pivotSafe ha) ?_) ?_) ?_
  all_goals
    apply localSafe ha
    · intro q hq
      simp only [List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hq
      first | (rcases hq with rfl|rfl <;> exact .inr rfl) | (rcases hq with rfl|rfl|rfl <;> exact .inr rfl)
    · change ∀ x ∈ ([] : List DataAccess), Permitted e a x
      simp
    · change ∀ c ∈ ([] : List String), c ∈ spec.callees
      simp

variable {v : Seed} {x j : Nat} {l : List Event}
theorem History.safe (ha : admitted e m a) (h : History e v n x j l) : Safe e a l := by
  induction h with
  | start =>
    constructor
    · intro w q h;cases h
    · intro q h;cases h
    · intro c h;cases h
  | @step _ _ _ _ _ _ _ j _ first second ih =>
    exact ih.join (((((roundsSafe ha).join ((prepSafe ha _).join (first.safe ha))).join
      (middleSafe ha _ _ _)).join ((prepSafe ha _).join (second.safe ha))).join (finishSafe ha _))

theorem traceSafe (he : Entry m a) (ha : admitted e m a) (h : trace e a x n v l) : Safe e a l := by
  have start := shortSafe ha he
  have next := start.join (extraSafe ha)
  unfold trace at h
  split at h
  · split at h
    · obtain ⟨tail,hist,rfl⟩ := h
      exact ((next.join (seedSafe ha he)).join (hist.safe ha)).join
        ((roundsSafe ha).join ((writeSafe ha he).join (closeSafe ha false)))
    · rw [h];exact next.join (closeSafe ha true)
  · rw [h];exact start.join (closeSafe ha true)

end Lantern.ARM64.ShuffledIndex

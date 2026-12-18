import LanternProofs.ARM64.ShuffledPermutation.Safe

namespace Lantern.ARM64.ShuffledPermutation

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ShuffledPermutation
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



theorem quietSafe (ha : admitted e m a) (i : Nat) :
    Safe e a ([ev e i]) := by
  apply localSafe ha
  · intro x hx
    simp only [limitLog,seedCopy,initial,front,seedEvents,preparations,metadata,initEvents,
      closing,recover,back,byteLog,pivotEvents,writeLog,firstLoad,ev,callEvent,startEvent,lastEvent,slots,rd,wr,
      List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl
    exact Or.inr rfl
  · intro x hx
    simp only [limitLog,seedCopy,initial,front,seedEvents,preparations,metadata,initEvents,
      closing,recover,back,byteLog,pivotEvents,writeLog,firstLoad,ev,callEvent,startEvent,lastEvent,slots,rd,wr,
      List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
  · change ∀ c ∈ ([] : List String), c ∈ spec.callees
    simp

theorem limitSafe (ha : admitted e m a) (he : Entry m a) :
    Safe e a (limitLog e a) := by
  apply localSafe ha
  · intro x hx
    simp only [limitLog,seedCopy,initial,front,seedEvents,preparations,metadata,initEvents,
      closing,recover,back,byteLog,pivotEvents,writeLog,firstLoad,ev,callEvent,startEvent,lastEvent,slots,rd,wr,
      List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact Or.inl rfl | exact Or.inr rfl
  · intro x hx
    simp only [limitLog,seedCopy,initial,front,seedEvents,preparations,metadata,initEvents,
      closing,recover,back,byteLog,pivotEvents,writeLog,firstLoad,ev,callEvent,startEvent,lastEvent,slots,rd,wr,
      List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
    · exact readPerm he.countFit (fun _ h => .inl h)
  · change ∀ c ∈ ([] : List String), c ∈ spec.callees
    simp

theorem workReadSafe (ha : admitted e m a) (he : Entry m a) :
    Safe e a ([ev e 16,ev e 17,ev e 18 (rd a.work 8),ev e 19,ev e 20]) := by
  apply localSafe ha
  · intro x hx
    simp only [limitLog,seedCopy,initial,front,seedEvents,preparations,metadata,initEvents,
      closing,recover,back,byteLog,pivotEvents,writeLog,firstLoad,ev,callEvent,startEvent,lastEvent,slots,rd,wr,
      List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl
    all_goals exact Or.inr rfl
  · intro x hx
    simp only [limitLog,seedCopy,initial,front,seedEvents,preparations,metadata,initEvents,
      closing,recover,back,byteLog,pivotEvents,writeLog,firstLoad,ev,callEvent,startEvent,lastEvent,slots,rd,wr,
      List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl
    · exact readPerm (by have := he.workFit;have := he.workHeader;unfold Fits at *;omega) (fun _ h => .inr (.inr (.inl h)))
  · change ∀ c ∈ ([] : List String), c ∈ spec.callees
    simp

theorem outReadSafe (ha : admitted e m a) (he : Entry m a) :
    Safe e a ([ev e 21,ev e 22,ev e 23 (rd a.out 8),ev e 24,ev e 25]) := by
  apply localSafe ha
  · intro x hx
    simp only [limitLog,seedCopy,initial,front,seedEvents,preparations,metadata,initEvents,
      closing,recover,back,byteLog,pivotEvents,writeLog,firstLoad,ev,callEvent,startEvent,lastEvent,slots,rd,wr,
      List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl
    all_goals exact Or.inr rfl
  · intro x hx
    simp only [limitLog,seedCopy,initial,front,seedEvents,preparations,metadata,initEvents,
      closing,recover,back,byteLog,pivotEvents,writeLog,firstLoad,ev,callEvent,startEvent,lastEvent,slots,rd,wr,
      List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl
    · exact readPerm (by have := he.outFit;have := he.outHeader;unfold Fits at *;omega) (fun _ h => .inr (.inr (.inr h)))
  · change ∀ c ∈ ([] : List String), c ∈ spec.callees
    simp

theorem metaSafe (ha : admitted e m a) (l : Layout m a n) :
    Safe e a (metadata e a) := by
  apply localSafe ha
  · intro x hx
    simp only [limitLog,seedCopy,initial,front,seedEvents,preparations,metadata,initEvents,
      closing,recover,back,byteLog,pivotEvents,writeLog,firstLoad,ev,callEvent,startEvent,lastEvent,slots,rd,wr,
      List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl
    all_goals exact Or.inr rfl
  · intro x hx
    simp only [limitLog,seedCopy,initial,front,seedEvents,preparations,metadata,initEvents,
      closing,recover,back,byteLog,pivotEvents,writeLog,firstLoad,ev,callEvent,startEvent,lastEvent,slots,rd,wr,
      List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl
    · exact dataPerm true (l.outFit (i := 8) (by omega)) (fun _ h => .inr (l.outRange (by omega) h))
    · exact dataPerm true (l.outFit (i := 16) (by omega)) (fun _ h => .inr (l.outRange (by omega) h))
  · change ∀ c ∈ ([] : List String), c ∈ spec.callees
    simp

theorem initSafe (ha : admitted e m a) (l : Layout m a n) (hk : k < n) :
    Safe e a (initEvents e a k) := by
  apply localSafe ha
  · intro x hx
    simp only [limitLog,seedCopy,initial,front,seedEvents,preparations,metadata,initEvents,
      closing,recover,back,byteLog,pivotEvents,writeLog,firstLoad,ev,callEvent,startEvent,lastEvent,slots,rd,wr,
      List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl
    all_goals exact Or.inr rfl
  · intro x hx
    simp only [limitLog,seedCopy,initial,front,seedEvents,preparations,metadata,initEvents,
      closing,recover,back,byteLog,pivotEvents,writeLog,firstLoad,ev,callEvent,startEvent,lastEvent,slots,rd,wr,
      List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl
    · exact slotPerm l hk true
  · change ∀ c ∈ ([] : List String), c ∈ spec.callees
    simp

theorem seedSafe (ha : admitted e m a) (he : Entry m a) :
    Safe e a (seedCopy e a) := by
  apply localSafe ha
  · intro x hx
    simp only [limitLog,seedCopy,initial,front,seedEvents,preparations,metadata,initEvents,
      closing,recover,back,byteLog,pivotEvents,writeLog,firstLoad,ev,callEvent,startEvent,lastEvent,slots,rd,wr,
      List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals exact Or.inr rfl
  · intro x hx
    simp only [limitLog,seedCopy,initial,front,seedEvents,preparations,metadata,initEvents,
      closing,recover,back,byteLog,pivotEvents,writeLog,firstLoad,ev,callEvent,startEvent,lastEvent,slots,rd,wr,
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
    simp only [limitLog,seedCopy,initial,front,seedEvents,preparations,metadata,initEvents,
      closing,recover,back,byteLog,pivotEvents,writeLog,firstLoad,ev,callEvent,startEvent,lastEvent,slots,rd,wr,
      List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals exact Or.inr rfl
  · intro x hx
    simp only [limitLog,seedCopy,initial,front,seedEvents,preparations,metadata,initEvents,
      closing,recover,back,byteLog,pivotEvents,writeLog,firstLoad,ev,callEvent,startEvent,lastEvent,slots,rd,wr,
      List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl
    · exact onStack ha true 128 (by decide)
    · exact onStack ha true 168 (by decide)
  · change ∀ c ∈ [e.calleeName e.base], c ∈ spec.callees
    rw [ha.1.call];intro c hc;obtain rfl := List.mem_singleton.mp hc;exact .head _

theorem closeSafe (ha : admitted e m a) (z : Exit) :
    Safe e a (closing z e) := by
  apply localSafe ha
  · intro x hx
    simp only [limitLog,seedCopy,initial,front,seedEvents,preparations,metadata,initEvents,
      closing,recover,back,byteLog,pivotEvents,writeLog,firstLoad,ev,callEvent,startEvent,lastEvent,slots,rd,wr,
      List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact Or.inl rfl | exact Or.inr rfl
  · intro x hx
    simp only [limitLog,seedCopy,initial,front,seedEvents,preparations,metadata,initEvents,
      closing,recover,back,byteLog,pivotEvents,writeLog,firstLoad,ev,callEvent,startEvent,lastEvent,slots,rd,wr,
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

theorem pivotSafe (ha : admitted e m a) :
    Safe e a (pivotEvents e) := by
  apply localSafe ha
  · intro x hx
    simp only [limitLog,seedCopy,initial,front,seedEvents,preparations,metadata,initEvents,
      closing,recover,back,byteLog,pivotEvents,writeLog,firstLoad,ev,callEvent,startEvent,lastEvent,slots,rd,wr,
      List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl
    all_goals exact Or.inr rfl
  · intro x hx
    simp only [limitLog,seedCopy,initial,front,seedEvents,preparations,metadata,initEvents,
      closing,recover,back,byteLog,pivotEvents,writeLog,firstLoad,ev,callEvent,startEvent,lastEvent,slots,rd,wr,
      List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl
    · exact onStack ha false 136 (by decide)
  · change ∀ c ∈ ([] : List String), c ∈ spec.callees
    simp

theorem loadSafe (ha : admitted e m a) (l : Layout m a n) (hk : k < n) :
    Safe e a (firstLoad e a k) := by
  apply localSafe ha
  · intro x hx
    simp only [limitLog,seedCopy,initial,front,seedEvents,preparations,metadata,initEvents,
      closing,recover,back,byteLog,pivotEvents,writeLog,firstLoad,ev,callEvent,startEvent,lastEvent,slots,rd,wr,
      List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl
    all_goals exact Or.inr rfl
  · intro x hx
    simp only [limitLog,seedCopy,initial,front,seedEvents,preparations,metadata,initEvents,
      closing,recover,back,byteLog,pivotEvents,writeLog,firstLoad,ev,callEvent,startEvent,lastEvent,slots,rd,wr,
      List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl
    · exact slotPerm l hk false
  · change ∀ c ∈ ([] : List String), c ∈ spec.callees
    simp

theorem byteSafe (ha : admitted e m a) (l : Layout m a n) (hp : p < n) :
    Safe e a (byteLog e a p) := by
  apply localSafe ha
  · intro x hx
    simp only [limitLog,seedCopy,initial,front,seedEvents,preparations,metadata,initEvents,
      closing,recover,back,byteLog,pivotEvents,writeLog,firstLoad,ev,callEvent,startEvent,lastEvent,slots,rd,wr,
      List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl
    all_goals exact Or.inr rfl
  · intro x hx
    simp only [limitLog,seedCopy,initial,front,seedEvents,preparations,metadata,initEvents,
      closing,recover,back,byteLog,pivotEvents,writeLog,firstLoad,ev,callEvent,startEvent,lastEvent,slots,rd,wr,
      List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl
    · exact digestPerm l hp
  · change ∀ c ∈ ([] : List String), c ∈ spec.callees
    simp

theorem writeSafe (ha : admitted e m a) (l : Layout m a n) (hk : k < n) :
    Safe e a (writeLog e a k) := by
  apply localSafe ha
  · intro x hx
    simp only [limitLog,seedCopy,initial,front,seedEvents,preparations,metadata,initEvents,
      closing,recover,back,byteLog,pivotEvents,writeLog,firstLoad,ev,callEvent,startEvent,lastEvent,slots,rd,wr,
      List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl
    all_goals exact Or.inr rfl
  · intro x hx
    simp only [limitLog,seedCopy,initial,front,seedEvents,preparations,metadata,initEvents,
      closing,recover,back,byteLog,pivotEvents,writeLog,firstLoad,ev,callEvent,startEvent,lastEvent,slots,rd,wr,
      List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl
    · exact slotPerm l hk true
  · change ∀ c ∈ ([] : List String), c ∈ spec.callees
    simp

theorem quiet0Safe (ha : admitted e m a) : Safe e a [ev e 14,ev e 15] :=
  (quietSafe ha 14).join (quietSafe ha 15)

theorem quiet1Safe (ha : admitted e m a) : Safe e a [ev e 29] :=
  quietSafe ha 29

theorem quiet2Safe (ha : admitted e m a) : Safe e a [ev e 30,ev e 31] :=
  (quietSafe ha 30).join (quietSafe ha 31)

theorem quiet3Safe (ha : admitted e m a) : Safe e a [ev e 43,ev e 44] :=
  (quietSafe ha 43).join (quietSafe ha 44)

theorem quiet4Safe (ha : admitted e m a) : Safe e a [ev e 56,ev e 57,ev e 58,ev e 59] :=
  (((quietSafe ha 56).join (quietSafe ha 57)).join (quietSafe ha 58)).join (quietSafe ha 59)

theorem quiet5Safe (ha : admitted e m a) : Safe e a [ev e 67,ev e 68] :=
  (quietSafe ha 67).join (quietSafe ha 68)

theorem quiet6Safe (ha : admitted e m a) : Safe e a [ev e 56,ev e 57,ev e 69] :=
  ((quietSafe ha 56).join (quietSafe ha 57)).join (quietSafe ha 69)

theorem quiet7Safe (ha : admitted e m a) : Safe e a [ev e 73,ev e 74] :=
  (quietSafe ha 73).join (quietSafe ha 74)

theorem quiet8Safe (ha : admitted e m a) : Safe e a [ev e 75] :=
  quietSafe ha 75

theorem quiet9Safe (ha : admitted e m a) : Safe e a [ev e 76,ev e 77] :=
  (quietSafe ha 76).join (quietSafe ha 77)

theorem quiet10Safe (ha : admitted e m a) : Safe e a [ev e 81,ev e 82,ev e 83] :=
  ((quietSafe ha 81).join (quietSafe ha 82)).join (quietSafe ha 83)

theorem quiet11Safe (ha : admitted e m a) : Safe e a [ev e 88,ev e 89] :=
  (quietSafe ha 88).join (quietSafe ha 89)

end Lantern.ARM64.ShuffledPermutation

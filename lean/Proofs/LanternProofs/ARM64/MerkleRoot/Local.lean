import LanternProofs.ARM64.MerkleRoot.Safe

namespace Lantern.ARM64.MerkleRoot

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.MerkleRoot
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep conditionLo subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2800000
set_option maxRecDepth 16000

open Lantern.Proofs.ARM64.lantern_sha256_at
  (linkedWords linkedArr linkedWords_length callDisp shaAddress shaOffset mkEvent fixEnv)
variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p k n : Nat}

open Lantern.ARM64.ForkDataRoot (Stable platform field store)
open Lantern.Reference.ForkDataRoot (Wrote)

theorem prefixSafe (he : Entry m a) (ha : admitted e m a) :
    Safe e a (prefixEvents e a) := by
  apply localSafe ha
  · intro x hx
    simp only [prefixEvents,front,setupEvents,advanceEvents,copies,copyEvents,outEvents,
      postEvents,recover,back,show List.range 4 = [0,1,2,3] by rfl,show List.range 8 = [0,1,2,3,4,5,6,7] by rfl,
      ev,callEvent,startEvent,endEvent,slots,rd,wr,List.flatMap_cons,List.flatMap_nil,
      List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact Or.inl rfl | exact Or.inr rfl
  · intro x hx
    simp only [prefixEvents,front,setupEvents,advanceEvents,copies,copyEvents,outEvents,
      postEvents,recover,back,show List.range 4 = [0,1,2,3] by rfl,show List.range 8 = [0,1,2,3,4,5,6,7] by rfl,
      ev,callEvent,startEvent,endEvent,slots,rd,wr,List.flatMap_cons,List.flatMap_nil,
      List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
    · exact readPerm he.depthFit (fun _ h => .inr (.inr h))
    · exact readPerm he.indexFit he.indexRead
    · exact onStack ha true 224 (by decide)
    · exact onStack ha true 232 (by decide)
    · exact onStack ha true 240 (by decide)
    · exact onStack ha true 248 (by decide)
  · change ∀ c ∈ ([] : List String), c ∈ spec.callees
    simp

theorem setupSafe (_he : Entry m a) (ha : admitted e m a) :
    Safe e a (setupEvents e) := by
  apply localSafe ha
  · intro x hx
    simp only [prefixEvents,front,setupEvents,advanceEvents,copies,copyEvents,outEvents,
      postEvents,recover,back,show List.range 4 = [0,1,2,3] by rfl,show List.range 8 = [0,1,2,3,4,5,6,7] by rfl,
      ev,callEvent,startEvent,endEvent,slots,rd,wr,List.flatMap_cons,List.flatMap_nil,
      List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl
    all_goals exact Or.inr rfl
  · change ∀ x ∈ ([] : List DataAccess), Permitted e a x
    simp
  · change ∀ c ∈ [e.calleeName e.base], c ∈ spec.callees
    rw [ha.1.call];intro c hc;obtain rfl := List.mem_singleton.mp hc;exact .head _

theorem advanceSafe (_he : Entry m a) (ha : admitted e m a) :
    Safe e a (advanceEvents e) := by
  apply localSafe ha
  · intro x hx
    simp only [prefixEvents,front,setupEvents,advanceEvents,copies,copyEvents,outEvents,
      postEvents,recover,back,show List.range 4 = [0,1,2,3] by rfl,show List.range 8 = [0,1,2,3,4,5,6,7] by rfl,
      ev,callEvent,startEvent,endEvent,slots,rd,wr,List.flatMap_cons,List.flatMap_nil,
      List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals exact Or.inr rfl
  · change ∀ x ∈ ([] : List DataAccess), Permitted e a x
    simp
  · change ∀ c ∈ ([] : List String), c ∈ spec.callees
    simp

theorem copiesSafe (_he : Entry m a) (ha : admitted e m a) {x y : Nat} (l : Source e a x) (r : Source e a y) :
    Safe e a (copies e x y) := by
  apply localSafe ha
  · intro x hx
    simp only [prefixEvents,front,setupEvents,advanceEvents,copies,copyEvents,outEvents,
      postEvents,recover,back,show List.range 4 = [0,1,2,3] by rfl,show List.range 8 = [0,1,2,3,4,5,6,7] by rfl,
      ev,callEvent,startEvent,endEvent,slots,rd,wr,List.flatMap_cons,List.flatMap_nil,
      List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals exact Or.inr rfl
  · intro x hx
    simp only [prefixEvents,front,setupEvents,advanceEvents,copies,copyEvents,outEvents,
      postEvents,recover,back,show List.range 4 = [0,1,2,3] by rfl,show List.range 8 = [0,1,2,3,4,5,6,7] by rfl,
      ev,callEvent,startEvent,endEvent,slots,rd,wr,List.flatMap_cons,List.flatMap_nil,
      List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact fromSource ha l 0 (by decide)
    · exact onStack ha true 120 (by decide)
    · exact fromSource ha r 0 (by decide)
    · exact onStack ha true 152 (by decide)
    · exact fromSource ha l 8 (by decide)
    · exact onStack ha true 128 (by decide)
    · exact fromSource ha r 8 (by decide)
    · exact onStack ha true 160 (by decide)
    · exact fromSource ha l 16 (by decide)
    · exact onStack ha true 136 (by decide)
    · exact fromSource ha r 16 (by decide)
    · exact onStack ha true 168 (by decide)
    · exact fromSource ha l 24 (by decide)
    · exact onStack ha true 144 (by decide)
    · exact fromSource ha r 24 (by decide)
    · exact onStack ha true 176 (by decide)
    · exact onStack ha true 184 (by decide)
  · change ∀ c ∈ ([] : List String), c ∈ spec.callees
    simp

theorem postSafe (he : Entry m a) (ha : admitted e m a) :
    Safe e a (postEvents e a) := by
  apply localSafe ha
  · intro x hx
    simp only [prefixEvents,front,setupEvents,advanceEvents,copies,copyEvents,outEvents,
      postEvents,recover,back,show List.range 4 = [0,1,2,3] by rfl,show List.range 8 = [0,1,2,3,4,5,6,7] by rfl,
      ev,callEvent,startEvent,endEvent,slots,rd,wr,List.flatMap_cons,List.flatMap_nil,
      List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact Or.inl rfl | exact Or.inr rfl
  · intro x hx
    simp only [prefixEvents,front,setupEvents,advanceEvents,copies,copyEvents,outEvents,
      postEvents,recover,back,show List.range 4 = [0,1,2,3] by rfl,show List.range 8 = [0,1,2,3,4,5,6,7] by rfl,
      ev,callEvent,startEvent,endEvent,slots,rd,wr,List.flatMap_cons,List.flatMap_nil,
      List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact onStack ha false 192 (by decide)
    · exact writePerm he 0 (by decide)
    · exact onStack ha false 200 (by decide)
    · exact writePerm he 8 (by decide)
    · exact onStack ha false 208 (by decide)
    · exact writePerm he 16 (by decide)
    · exact onStack ha false 216 (by decide)
    · exact writePerm he 24 (by decide)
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

theorem chooseSafe (ha : admitted e m a) (n idx : Nat) : Safe e a (choose e n idx) := by
  apply localSafe ha
  · intro x hx
    unfold choose at hx
    split at hx
    · simp only [List.append_nil,List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl <;> exact .inr rfl
    · split at hx <;> simp only [List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
      · rcases hx with rfl|rfl|rfl|rfl|rfl <;> exact .inr rfl
      · rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact .inr rfl
  · unfold choose;split_ifs <;> simp [ev]
  · unfold choose;split_ifs <;> simp [ev,calls]

theorem History.safe {idx cur : Nat} (he : Entry m a) (ha : admitted e m a)
    (h : History e a p idx n cur l) : Safe e a l := by
  induction h with
  | @stop s t log p idx cur x y hash =>
    have prep := (chooseSafe ha 0 idx).join (copiesSafe he ha x y)
    exact (prep.join ((setupSafe he ha).join (hash.safe ha))).join (postSafe he ha)
  | @more s t log p idx n cur tail x y hash rest ih =>
    have prep := (chooseSafe ha (n+1) idx).join (copiesSafe he ha x y)
    exact ((prep.join ((setupSafe he ha).join (hash.safe ha))).join (advanceSafe he ha)).join ih

theorem passLength {s t : State} {idx cur : Nat} (hash : HashRun e s t l) :
    (passEvents e a p idx n cur l).length ≤ 8560 := by
  have hl : l.length ≤ 8530 := Nat.le_trans hash.result.steps (show 530 + 4000 * (((64 : Nat) + 8) / 64 + 1) ≤ 8530 by decide)
  have hc : (prepareEvents e a p idx n cur).length ≤ 25 := by
    rw [prepareEvents,List.length_append]
    have z : (copies e (lptr n idx cur p) (rptr a (low e+224) n idx cur p)).length = 18 := rfl
    rw [z];unfold choose;split_ifs <;> simp
  have x : (setupEvents e).length = 5 := rfl
  simp only [passEvents,List.length_append]
  omega

theorem History.length {idx cur : Nat} (h : History e a p idx n cur l) :
    l.length ≤ 8600 + 8600*n := by
  induction h with
  | @stop s t log p idx cur x y hash =>
    have := passLength (a := a) (p := p) (idx := idx) (n := 0) (cur := cur) hash
    rw [List.length_append,show (postEvents e a).length = 18 by rfl];omega
  | @more s t log p idx n cur tail x y hash rest ih =>
    have := passLength (a := a) (p := p) (idx := idx) (n := n+1) (cur := cur) hash
    rw [List.length_append,List.length_append,show (advanceEvents e).length = 7 by rfl];omega

end Lantern.ARM64.MerkleRoot

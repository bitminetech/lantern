import LanternProofs.RISCV64.MerkleBranch.Safe

noncomputable section
namespace Lantern.Proofs.RISCV64.MerkleBranch

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.MerkleBranch
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open lantern_sha256_at.Steps (shaOffset CodeLoaded)
open lantern_sha256_at (shaAddress)

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args}
theorem prefixSafe (he : Entry m a) (ha : admitted e m a) :
    Safe e a (prefixEvents e a) := by
  apply localSafe ha
  · intro x hx
    simp only [prefixEvents,opening,setupEvents,advanceEvents,copies,copyEvents,comparison,cmpEvents,
      postEvents,back,show List.range 4 = [0,1,2,3] by rfl,show List.range 8 = [0,1,2,3,4,5,6,7] by rfl,
      linkEvent,quiet,rwEvent,row,List.flatMap_cons,List.flatMap_nil,
      List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact Or.inl rfl | exact Or.inr rfl
  · intro x hx
    simp only [prefixEvents,opening,setupEvents,advanceEvents,copies,copyEvents,comparison,cmpEvents,
      postEvents,back,show List.range 4 = [0,1,2,3] by rfl,show List.range 8 = [0,1,2,3,4,5,6,7] by rfl,
      linkEvent,quiet,rwEvent,row,List.flatMap_cons,List.flatMap_nil,
      List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact onStack ha true 128 (by decide)
    · exact onStack ha true 136 (by decide)
    · exact onStack ha true 144 (by decide)
    · exact onStack ha true 152 (by decide)
    · exact onStack ha true 160 (by decide)
    · exact onStack ha true 168 (by decide)
    · exact onStack ha true 176 (by decide)
    · exact onStack ha true 184 (by decide)
    · exact onStack ha true 192 (by decide)
    · exact onStack ha true 200 (by decide)
    · exact onStack ha true 208 (by decide)
    · exact readPerm he.depthFit (fun _ h => .inr (.inr (.inl h)))
    · exact readPerm he.indexFit (fun _ h => .inr (.inr (.inr (.inl h))))
  · change ∀ c ∈ ([] : List String), c ∈ spec.callees
    simp

theorem setupSafe (_he : Entry m a) (ha : admitted e m a) :
    Safe e a (setupEvents e) := by
  apply localSafe ha
  · intro x hx
    simp only [prefixEvents,opening,setupEvents,advanceEvents,copies,copyEvents,comparison,cmpEvents,
      postEvents,back,show List.range 4 = [0,1,2,3] by rfl,show List.range 8 = [0,1,2,3,4,5,6,7] by rfl,
      linkEvent,quiet,rwEvent,row,List.flatMap_cons,List.flatMap_nil,
      List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals exact Or.inr rfl
  · change ∀ x ∈ ([] : List DataAccess), Permitted e a x
    simp
  · change ∀ c ∈ [e.calleeName e.base], c ∈ spec.callees
    rw [callName ha];intro c hc;obtain rfl := List.mem_singleton.mp hc;exact .head _

theorem advanceSafe (_he : Entry m a) (ha : admitted e m a) :
    Safe e a (advanceEvents e) := by
  apply localSafe ha
  · intro x hx
    simp only [prefixEvents,opening,setupEvents,advanceEvents,copies,copyEvents,comparison,cmpEvents,
      postEvents,back,show List.range 4 = [0,1,2,3] by rfl,show List.range 8 = [0,1,2,3,4,5,6,7] by rfl,
      linkEvent,quiet,rwEvent,row,List.flatMap_cons,List.flatMap_nil,
      List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl
    all_goals exact Or.inr rfl
  · change ∀ x ∈ ([] : List DataAccess), Permitted e a x
    simp
  · change ∀ c ∈ ([] : List String), c ∈ spec.callees
    simp

theorem copiesSafe (_he : Entry m a) (ha : admitted e m a) {x y : Nat} (l : Source e a x) (r : Source e a y) :
    Safe e a (copies e x y) := by
  apply localSafe ha
  · intro x hx
    simp only [prefixEvents,opening,setupEvents,advanceEvents,copies,copyEvents,comparison,cmpEvents,
      postEvents,back,show List.range 4 = [0,1,2,3] by rfl,show List.range 8 = [0,1,2,3,4,5,6,7] by rfl,
      linkEvent,quiet,rwEvent,row,List.flatMap_cons,List.flatMap_nil,
      List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals exact Or.inr rfl
  · intro x hx
    simp only [prefixEvents,opening,setupEvents,advanceEvents,copies,copyEvents,comparison,cmpEvents,
      postEvents,back,show List.range 4 = [0,1,2,3] by rfl,show List.range 8 = [0,1,2,3,4,5,6,7] by rfl,
      linkEvent,quiet,rwEvent,row,List.flatMap_cons,List.flatMap_nil,
      List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact fromSource ha l 0 (by decide)
    · exact onStack ha true 24 (by decide)
    · exact fromSource ha r 0 (by decide)
    · exact onStack ha true 56 (by decide)
    · exact fromSource ha l 8 (by decide)
    · exact onStack ha true 32 (by decide)
    · exact fromSource ha r 8 (by decide)
    · exact onStack ha true 64 (by decide)
    · exact fromSource ha l 16 (by decide)
    · exact onStack ha true 40 (by decide)
    · exact fromSource ha r 16 (by decide)
    · exact onStack ha true 72 (by decide)
    · exact fromSource ha l 24 (by decide)
    · exact onStack ha true 48 (by decide)
    · exact fromSource ha r 24 (by decide)
    · exact onStack ha true 80 (by decide)
    · exact onStack ha true 88 (by decide)
  · change ∀ c ∈ ([] : List String), c ∈ spec.callees
    simp

theorem postSafe (he : Entry m a) (ha : admitted e m a) {cur : Nat} (src : Source e a cur) :
    Safe e a (postEvents e a cur) := by
  apply localSafe ha
  · intro x hx
    simp only [prefixEvents,opening,setupEvents,advanceEvents,copies,copyEvents,comparison,cmpEvents,
      postEvents,back,show List.range 4 = [0,1,2,3] by rfl,show List.range 8 = [0,1,2,3,4,5,6,7] by rfl,
      linkEvent,quiet,rwEvent,row,List.flatMap_cons,List.flatMap_nil,
      List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact Or.inl rfl | exact Or.inr rfl
  · intro x hx
    simp only [prefixEvents,opening,setupEvents,advanceEvents,copies,copyEvents,comparison,cmpEvents,
      postEvents,back,show List.range 4 = [0,1,2,3] by rfl,show List.range 8 = [0,1,2,3,4,5,6,7] by rfl,
      linkEvent,quiet,rwEvent,row,List.flatMap_cons,List.flatMap_nil,
      List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact fromSource ha src 0 (by decide)
    · exact fromSource ha (p := a.root) (.inl ⟨he.rootFit,he.rootAlign,fun _ hq => .inr (.inr (.inr (.inr hq)))⟩) 0 (by decide)
    · exact fromSource ha src 8 (by decide)
    · exact fromSource ha (p := a.root) (.inl ⟨he.rootFit,he.rootAlign,fun _ hq => .inr (.inr (.inr (.inr hq)))⟩) 8 (by decide)
    · exact fromSource ha src 16 (by decide)
    · exact fromSource ha (p := a.root) (.inl ⟨he.rootFit,he.rootAlign,fun _ hq => .inr (.inr (.inr (.inr hq)))⟩) 16 (by decide)
    · exact fromSource ha src 24 (by decide)
    · exact fromSource ha (p := a.root) (.inl ⟨he.rootFit,he.rootAlign,fun _ hq => .inr (.inr (.inr (.inr hq)))⟩) 24 (by decide)
    · exact writePerm he
    · exact onStack ha false 128 (by decide)
    · exact onStack ha false 136 (by decide)
    · exact onStack ha false 144 (by decide)
    · exact onStack ha false 152 (by decide)
    · exact onStack ha false 160 (by decide)
    · exact onStack ha false 168 (by decide)
    · exact onStack ha false 176 (by decide)
    · exact onStack ha false 184 (by decide)
    · exact onStack ha false 192 (by decide)
    · exact onStack ha false 200 (by decide)
    · exact onStack ha false 208 (by decide)
  · change ∀ c ∈ ([] : List String), c ∈ spec.callees
    simp
theorem chooseSafe (ha : admitted e m a) (idx : Nat) : Safe e a (choose e idx) := by
  apply localSafe ha
  · intro x hx
    unfold choose at hx
    split at hx <;> simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    · rcases hx with rfl|rfl|rfl|rfl|rfl <;> exact .inr rfl
    · rcases hx with (rfl|rfl|rfl|rfl|rfl)|rfl|rfl <;> exact .inr rfl
  · unfold choose;split <;> simp [quiet,row]
  · unfold choose;split <;> simp [quiet,row,calls]

theorem History.safe {idx cur : Nat} (he : Entry m a) (ha : admitted e m a)
    (h : History e a p idx n cur l) : Safe e a l := by
  induction h with
  | stop loc => exact postSafe he ha loc
  | @more u s f log p idx n cur tail loc branch hash rest ih =>
    have src : Source e a (lptr idx cur p) ∧ Source e a (rptr idx cur p) := by
      unfold lptr rptr;split <;> exact ⟨by assumption,by assumption⟩
    have z := (chooseSafe ha idx).join (copiesSafe he ha src.1 src.2)
    exact ((z.join ((setupSafe he ha).join (hash.safe ha))).join (advanceSafe he ha)).join ih

theorem History.length {idx cur : Nat} (h : History e a p idx n cur l) :
    l.length ≤ 34 + (90 + (21 + Crypto.RISCV64.callSteps 64))*n := by
  induction h with
  | stop loc => exact Nat.le_refl _
  | @more u s f log p idx n cur tail loc branch hash rest ih =>
    have hl : log.length ≤ 21 + Crypto.RISCV64.callSteps 64 := hash.result.steps
    have hc : (prepareEvents e p idx cur).length ≤ 25 := by
      rw [prepareEvents,List.length_append]
      have z : (copies e (lptr idx cur p) (rptr idx cur p)).length = 18 := rfl
      rw [z];unfold choose;split <;> simp
    have x : (setupEvents e).length = 6 := rfl
    have y : (advanceEvents e).length = 5 := rfl
    simp only [passEvents,List.length_append]
    rw [Nat.mul_succ]
    omega

end Lantern.Proofs.RISCV64.MerkleBranch

import LanternProofs.X86_64.BuilderPaymentQuorum.Steps
import LanternProofs.X86_64.CheckpointBlock.Execution


namespace Lantern.Proofs.X86_64.CheckpointBlock

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.CheckpointBlock
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem


open Lantern.Reference.Ancestor (Args argsList Shape Readable Writable)
open Lantern.Reference.GetAncestor (Slots loc word byte address location)
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000

open Lantern.Reference.Ancestor (index target)
open BuilderPaymentQuorum (Clean Saved run_mono run_append bytesLoaded_of_agree offset_lt)
open Lantern.X86_64.Ancestor (floatingState)
variable {g : Bool} {e : Contract.Env} {m : Memory} {a : Args} {c : Val}
  {s t f : Cpu} {xs : List (Nat × Val)}

def Safe (e : Contract.Env) (a : Args) (x : DataAccess) : Prop :=
  ∀ q, q ∈ x.addresses → ¬stack e q → if x.write then Writable a q else Readable a q

theorem localAccess (h : Layout g e a c) (v : Valid e m a)
    (w : Bool) (d : Nat) (hd : d+8 ≤ depth g) :
    Safe e a ⟨w,low g e + addr d,8⟩ := by
  intro q hq ns
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  exact (ns (cellIn h v d hd j (List.mem_range.mp hj))).elim

theorem argAccess {p n : Nat} (hf : Fits p n) (hw : 8 ≤ n) (w : Bool)
    (ok : ∀ x, Within p n x → if w then Writable a x else Readable a x) :
    Safe e a ⟨w,addr p,8⟩ := by
  intro x hx _
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
  apply ok
  unfold addr
  rw [← BitVec.ofNat_add]
  exact byte hf (Nat.le_refl p) (Nat.add_le_add_left hw _) (List.mem_range.mp hj)

theorem fieldWithin {p n off i : Nat} (hf : Fits p n) (ho : off + 8 ≤ n) (hi : i < 8) :
    Within p n (addr (p + off) + addr i) := by
  unfold addr
  rw [← BitVec.ofNat_add]
  exact byte hf (by omega) (by omega) hi

theorem safeChild (h : Layout g e a c) (v : Valid e m a) (he : Entry m a)
    (test : high m a = 0) (pr : Pre g e m a c s) (x : DataAccess) (hx : x ∈ subData g e a c s) :
    Safe e a x := by
  have ent := (prepared test h v he pr.cells).2
  rcases Lantern.X86_64.Ancestor.allowed (child e c a s) _ _ ent x hx with
    rfl | ⟨d,fit,rfl⟩ | ⟨d,fit,rfl⟩ | ⟨d,fit,rfl⟩ | ⟨d,fit,rfl⟩
  · change Safe e a ⟨false,s.regs.get .rsp,8⟩
    rw [pr.sp]
    simpa [addr] using localAccess h v false 0 (by cases g <;> decide)
  all_goals
    intro p hp ns
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
  · exact writeParent h.chosen h v ns (fieldWithin ent.outFits fit (List.mem_range.mp hj))
  · exact readParent h.chosen h v ns (.inl (fieldWithin ent.storeFit fit (List.mem_range.mp hj)))
  · exact readParent h.chosen h v ns (.inr (.inl (fieldWithin ent.nodeFit fit (List.mem_range.mp hj))))
  · exact readParent h.chosen h v ns (.inr (.inr (fieldWithin ent.slotFit fit (List.mem_range.mp hj))))

theorem safe (h : Layout g e a c) (v : Valid e m a) (he : Entry m a)
    (pr : high m a = 0 → Pre g e m a c s) (x : DataAccess) (hx : x ∈ items g e m a c s) :
    Safe e a x := by
  have outerOk : Safe e a ⟨false,caller e,8⟩ := by
    rw [← topLoc g e]
    exact localAccess h v _ _ (by cases g <;> decide)
  have slotOk : Safe e a ⟨false,addr a.slot,8⟩ :=
    argAccess he.slotFit (by decide) false (fun _ r => Or.inr (Or.inr r))
  unfold items at hx
  split at hx
  · rename_i test
    simp only [preData,tailData,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with (rfl|rfl|rfl) | body | rfl
    · exact slotOk
    · exact localAccess h v _ _ (by unfold depth; decide)
    · exact localAccess h v _ _ (by unfold depth; decide)
    · exact safeChild h v he test (pr test) x body
    · exact outerOk
  · simp [tailData] at hx
    rcases hx with rfl|rfl
    · exact slotOk
    · exact outerOk

theorem data (h : Layout g e a c) (v : Valid e m a) (he : Entry m a)
    (pr : high m a = 0 → Pre g e m a c s) {l : List (Cpu × Instr)}
    (acc : accessList l = items g e m a c s) (w : Bool) (q : Val) (hq : q ∈ dataBytes e w l) :
    if w then Writable a q else Readable a q := by
  unfold dataBytes at hq
  rw [acc] at hq
  have outside := (List.mem_filter.mp hq).2
  obtain ⟨x,hx,hp⟩ := List.mem_flatMap.mp (List.mem_filter.mp hq).1
  rw [← beq_iff_eq.mp (List.mem_filter.mp hx).2]
  apply safe h v he pr x (List.mem_filter.mp hx).1 q hp
  intro st
  simp [st] at outside

end Lantern.Proofs.X86_64.CheckpointBlock

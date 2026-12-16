import LanternProofs.RISCV64.GetAncestor.Execution


noncomputable section
set_option maxRecDepth 262144

namespace Lantern.Proofs.RISCV64.GetAncestor

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models
open Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Contract
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

open Lantern.Reference.GetAncestor

open Lantern.Reference.Ancestor (Args argsList Shape)
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000

open _root_.Lantern.RISCV64.lantern_get_total_active_balance (isRet isCall mkEvent)
open Lantern.Reference.Ancestor (index target)
set_option maxRecDepth 120000


open _root_.Lantern.Proofs.RISCV64.BuilderPaymentQuorum (cpuPut_reg_ne cpuPut_reg_eq canReadSpan_of Saved regKept)
variable {g : Bool} {e : Env} {m : Lantern.Reference.Memory} {a : Args} {l : Site}
  {u w z : SailMachine} {s t f : CPU} {xs : List (Nat × Addr)}

def Safe (e : Env) (a : Args) (x : DataAccess) : Prop :=
  ∀ q, q ∈ x.addresses → ¬stack e q → if x.write then Writable a q else Readable a q

theorem localAccess (v : Valid g e m a) (w : Bool) (d : Nat) (hd : d+8 ≤ depth g) :
    Safe e a ⟨w,low g e + addr d,8⟩ := by
  intro q hq ns
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  exact (ns (cellIn v d hd j (List.mem_range.mp hj))).elim

theorem argAccess {p n : Nat} (hf : Fits p n) (hw : 8 ≤ n) (w : Bool)
    (ok : ∀ x, Within p n x → if w then Writable a x else Readable a x) :
    Safe e a ⟨w,addr p,8⟩ := by
  intro x hx _
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
  apply ok
  unfold addr
  rw [← BitVec.ofNat_add]
  exact byte hf (Nat.le_refl p) (Nat.add_le_add_left hw _) (List.mem_range.mp hj)

theorem safeChild (h : Layout g e a l) (v : Valid g e m a) (he : Entry m a)
    (pr : Pre g e m a l u s) (x : DataAccess)
    (hx : x ∈ (subLog g e a l u s).flatMap Event.accesses) : Safe e a x := by
  have ent := (prepared h.chosen v he pr.cells).2
  have leaf := Ancestor.safety (child e l a u s) _ _ ent
  intro p hp ns
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
  rcases leaf.accesses _ hx with
    ⟨d,fit,rfl⟩ | ⟨d,fit,rfl⟩ | ⟨d,fit,rfl⟩ | ⟨d,fit,rfl⟩
  · exact writeParent h.chosen v ns (addr_within_sub ent.outFits fit (List.mem_range.mp hj))
  · exact readParent h.chosen v ns (.inl (addr_within_sub ent.storeFit fit (List.mem_range.mp hj)))
  · exact readParent h.chosen v ns (.inr (.inl (addr_within_sub ent.nodeFit fit (List.mem_range.mp hj))))
  · exact readParent h.chosen v ns (.inr (.inr (addr_within_sub ent.slotFit fit (List.mem_range.mp hj))))

theorem safe (h : Layout g e a l) (v : Valid g e m a) (he : Entry m a)
    (pr : Pre g e m a l u s) (x : DataAccess)
    (hx : x ∈ (trace g e m a l u s).flatMap Event.accesses) : Safe e a x := by
  have hw := minWidth a
  simp only [trace,List.flatMap_append,List.mem_append] at hx
  rcases hx with start | body | last
  · cases g
    · simp only [preLog,ite_true,Bool.false_eq_true,↓reduceIte,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.nil_append,List.cons_append,List.mem_cons,List.not_mem_nil,or_false] at start
      rcases start with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact localAccess v _ _ (by decide)
      · exact localAccess v _ _ (by decide)
      · exact argAccess he.nodeFit hw false (fun _ r => Or.inr (Or.inl r))
      · exact argAccess he.slotFit (by decide) false (fun _ r => Or.inr (Or.inr r))
      all_goals exact localAccess v _ _ (by decide)
    · simp only [preLog,ite_true,Bool.false_eq_true,↓reduceIte,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.nil_append,List.cons_append,List.mem_cons,List.not_mem_nil,or_false] at start
      subst x;exact localAccess v _ _ (by decide)
  · exact safeChild h v he pr x body
  · cases g
    · cases hc : completed m a
      · simp only [afterLog,hc,missLog,lastLog,ite_true,Bool.false_eq_true,↓reduceIte,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.nil_append,List.cons_append,List.mem_cons,List.not_mem_nil,or_false] at last
        subst x;exact localAccess v _ _ (by decide)
      · simp only [afterLog,hc,hitLog,lastLog,ite_true,Bool.false_eq_true,↓reduceIte,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.nil_append,List.cons_append,List.mem_cons,List.not_mem_nil,or_false] at last
        rcases last with rfl|rfl|rfl|rfl|rfl
        · exact localAccess v _ _ (by decide)
        · exact localAccess v _ _ (by decide)
        · exact localAccess v _ _ (by decide)
        · exact argAccess he.outFits hw true (fun _ r => r)
        · exact localAccess v _ _ (by decide)
    · simp only [afterLog,lastLog,ite_true,Bool.false_eq_true,↓reduceIte,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.nil_append,List.cons_append,List.mem_cons,List.not_mem_nil,or_false] at last
      subst x;exact localAccess v _ _ (by decide)

theorem data (h : Layout g e a l) (v : Valid g e m a) (he : Entry m a)
    (pr : Pre g e m a l u s) (b : Bool) (q : Addr)
    (hq : q ∈ dataBytes e b (trace g e m a l u s)) :
    if b then Writable a q else Readable a q := by
  have outside := (List.mem_filter.mp hq).2
  obtain ⟨x,hx,hp⟩ := List.mem_flatMap.mp (List.mem_filter.mp hq).1
  rw [← beq_iff_eq.mp (List.mem_filter.mp hx).2]
  apply safe h v he pr x (List.mem_filter.mp hx).1 q hp
  intro st
  simp [st] at outside

end Lantern.Proofs.RISCV64.GetAncestor

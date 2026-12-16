import LanternProofs.ARM64.NodeEntryServing.Bounds

namespace Lantern.Proofs.ARM64.NodeEntryServing

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.NodeEntryServing Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000

set_option linter.unusedSimpArgs false

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {l : Site} {s t : State}

def machine : Machine Args where
  Env := Contract.Env
  Final := Arm64.State
  admissible e m a := Admit e m a ∧ ∃ l, Layout e a l
  stack := stack
  exec := Exec
  returned := Returned
  samePublic e d := SamePublic e d ∧
    ∀ a, (∃ l, Layout e a l) → (∃ l, Layout d a l) →
      ∃ l, Layout e a l ∧ Layout d a l




def Ordinary (a : Args) (x : DataAccess) :=
  x = ⟨false,addr a.out,8⟩ ∨ x = ⟨true,addr a.out,8⟩ ∨
    (∃ d, d+8 ≤ a.count*a.stride ∧ x = ⟨false,addr (a.table+d),8⟩) ∨
    (∃ d, d+8 ≤ 32 ∧ x = ⟨false,addr (a.layout+d),8⟩) ∨
    ∃ d, d+8 ≤ 248 ∧ x = ⟨false,addr (a.block+d),8⟩

theorem inner (ent : Entry m a) (x : DataAccess) {k : Nat} (key : k = 72 ∨ k = 216)
    (hx : x ∈ (body e a l m k).flatMap Event.accesses) : Ordinary a x := by
  have safe := Lantern.ARM64.NodeServing.safety (model e a l) m (query a k) (ent.callee key)
  rcases safe.accesses x hx with out|tbl|layout|⟨d,fit,rfl⟩
  · exact .inr (.inl out)
  · exact .inr (.inr (.inl tbl))
  · exact .inr (.inr (.inr (.inl layout)))
  · refine .inr (.inr (.inr (.inr ⟨k+d,by omega,?_⟩)))
    simp only [query,Nat.add_assoc]
theorem permitted (v : Admit e m a) (ent : Entry m a) (x : DataAccess)
    (hx : x ∈ (trace e m a l).flatMap Event.accesses) :
    Ordinary a x ∨ ∀ j < x.bytes, stack e (x.address + addr j) := by
  have out : Ordinary a ⟨false,addr a.out,8⟩ := .inl rfl
  have slot (k : Nat) (hk : k + 8 ≤ 48) : ∀ j < 8, stack e (addr (frameBase e a+k) + addr j) :=
    fun _ hj => slotByte e v hk hj
  revert hx
  by_cases ok : NodeServing.ref m (query a 72) = 0 <;>
    simp only [trace,preTrace,saveTrace,reserveEvent,row,epilogue,atStep,retryTrace,testTrace,ok,ite_true,ite_false,List.flatMap_append,List.flatMap_cons,
      List.flatMap_nil,List.cons_append,List.nil_append,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,false_or,or_imp] <;>
    repeat' first | apply And.intro | (rintro rfl; first | exact Or.inl out | exact Or.inr (slot 0 (by decide)) | exact Or.inr (slot 8 (by decide)) | exact Or.inr (slot 16 (by decide)) | exact Or.inr (slot 24 (by decide)) | exact Or.inr (slot 32 (by decide)) | exact Or.inr (slot 40 (by decide))) |
      (intro h; first | exact Or.inl (inner ent x (.inl rfl) h) | exact Or.inl (inner ent x (.inr rfl) h))

theorem access (v : Admit e m a) (ent : Entry m a)
    (w : Bool) (q : Lantern.Reference.Address) (h : q ∈ dataBytes e w (trace e m a l)) :
    if w then Within a.out 8 q else Readable a q ∨ Within a.out 8 q := by
  have outside := (List.mem_filter.mp h).2
  obtain ⟨x,hx,hq⟩ := List.mem_flatMap.mp (List.mem_filter.mp h).1
  obtain ⟨hx,hw⟩ := List.mem_filter.mp hx
  rw [← beq_iff_eq.mp hw]
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  have lt := List.mem_range.mp hj
  rcases permitted v ent x hx with (rfl | rfl | ⟨d,hd,rfl⟩ | ⟨d,hd,rfl⟩ | ⟨d,hd,rfl⟩) | st
  · exact Or.inr (addr_within_sub ent.outFits (by decide : 0 + 8 ≤ 8) lt)
  · exact addr_within_sub ent.outFits (by decide : 0 + 8 ≤ 8) lt
  · exact Or.inl (Or.inl (addr_within_sub ent.tableFit hd lt))
  · exact Or.inl (Or.inr (Or.inl (addr_within_sub ent.layoutFit hd lt)))
  · exact Or.inl (Or.inr (Or.inr (addr_within_sub ent.blockFit hd lt)))
  · have eq := st j lt
    unfold addr at eq
    simp [eq] at outside

end Lantern.Proofs.ARM64.NodeEntryServing

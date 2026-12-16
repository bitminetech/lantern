import LanternProofs.ARM64.DbFindRoot.Bounds

namespace Lantern.Proofs.ARM64.DbFindRoot

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.DbFindRoot Lantern.Contract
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
    (∃ d, d+8 ≤ a.extent ∧ x = ⟨false,addr (a.table+d),8⟩) ∨
    ∃ d, d+8 ≤ 32 ∧ x = ⟨false,addr (a.query+d),8⟩

theorem permitted (v : Admit e m a) (ent : Entry m a) (x : DataAccess)
    (hx : x ∈ (trace e m a l).flatMap Event.accesses) :
    Ordinary a x ∨ ∀ j < x.bytes, stack e (x.address + addr j) := by
  have safe := Lantern.ARM64.DbFind.safety (model e a l) m a ent.toEntry
  have load : Ordinary a ⟨false,addr (a.table+8),8⟩ :=
    .inr (.inr (.inl ⟨8,by have := ent.headerFit;omega,rfl⟩))
  have out : Ordinary a ⟨false,addr a.out,8⟩ := .inl rfl
  have dst : Ordinary a ⟨true,addr a.out,8⟩ := .inr (.inl rfl)

  have slot (k : Nat) (hk : k + 8 ≤ 16) : ∀ j < 8, stack e (addr (frameBase e a+k) + addr j) :=
    fun _ hj => slotByte e v hk hj
  simp only [trace,List.flatMap_append,List.mem_append] at hx
  rcases hx with (before|inside)|after
  · simp only [preTrace,saveTrace,reserveEvent,row,suffixTrace,testTrace,calcTrace,writeTrace,epilogue,atStep,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at before
    rcases before with rfl|rfl <;> right <;>
      first | exact slot 0 (by decide) | exact slot 8 (by decide)
  · exact .inl (.inr (safe.accesses _ inside))
  · revert after
    by_cases ok : found m a = missing <;>
      simp only [preTrace,saveTrace,reserveEvent,row,suffixTrace,testTrace,calcTrace,writeTrace,epilogue,atStep,ok,ite_true,ite_false,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false,or_imp] <;>
      repeat' first | apply And.intro | (rintro rfl; first | exact Or.inl load | exact Or.inl out | exact Or.inl dst | exact Or.inr (slot 0 (by decide)) | exact Or.inr (slot 8 (by decide)))

theorem access (v : Admit e m a) (ent : Entry m a)
    (w : Bool) (q : Lantern.Reference.Address) (h : q ∈ dataBytes e w (trace e m a l)) :
    if w then Writable a q else Readable a q := by
  have outside := (List.mem_filter.mp h).2
  obtain ⟨x,hx,hq⟩ := List.mem_flatMap.mp (List.mem_filter.mp h).1
  obtain ⟨hx,hw⟩ := List.mem_filter.mp hx
  rw [← beq_iff_eq.mp hw]
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  have lt := List.mem_range.mp hj
  rcases permitted v ent x hx with (rfl | rfl | ⟨d,hd,rfl⟩ | ⟨d,hd,rfl⟩) | st
  · exact Or.inr (addr_within_sub ent.outFits (by decide : 0 + 8 ≤ 8) lt)
  · exact addr_within_sub ent.outFits (by decide : 0 + 8 ≤ 8) lt
  · exact Or.inl (Or.inl (addr_within_sub ent.tableFit hd lt))
  · exact Or.inl (Or.inr (addr_within_sub ent.queryFit hd lt))
  · have eq := st j lt
    unfold addr at eq
    simp [eq] at outside

end Lantern.Proofs.ARM64.DbFindRoot

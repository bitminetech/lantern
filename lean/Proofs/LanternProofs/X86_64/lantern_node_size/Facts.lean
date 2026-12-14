import LanternProofs.X86_64.lantern_node_size.Complete

namespace Lantern.Proofs.X86_64.lantern_node_size

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.NodeSize Lantern.Proofs.NodeSize Lantern.Proofs.DbSize
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers

set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

def flat (t : Trace) : Bool :=
  t.all (fun p => !isReturn p.2 && !isCall p.2)

def nodeReads (a : Args) (xs : List DataAccess) : Prop :=
  ∀ d ∈ xs, ∃ f : Field, d = readField a f

theorem nodeReadsAppend (a : Args) (xs ys : List DataAccess)
    (hx : nodeReads a xs) (hy : nodeReads a ys) : nodeReads a (xs ++ ys) := by
  intro d hd
  rcases List.mem_append.mp hd with h | h
  · exact hx d h
  · exact hy d h

private theorem nodeReadsField (a : Args) (field : Field) : nodeReads a [readField a field] := by
  intro d h
  exact ⟨field, List.mem_singleton.mp h⟩

private theorem nodeReadsNil (a : Args) : nodeReads a [] := by
  simp [nodeReads]

def Slice.sound (a : Args) (p : Slice) : Prop := flat p.trace = true ∧ nodeReads a p.reads

theorem nextSound {a : Args} {part : Slice} {rest : RunPlan}
    {condition : Prop} [Decidable condition] (first : part.sound a) (next : rest.slice.sound a) :
    (nextPlan condition part rest).slice.sound a := by
  unfold nextPlan
  split
  · refine ⟨?_, nodeReadsAppend a _ _ first.2 next.2⟩
    change flat (part.trace ++ rest.slice.trace) = true
    unfold flat
    rw [List.all_append]
    change (flat part.trace && flat rest.slice.trace) = true
    rw [first.1, next.1]
    rfl
  · exact first

theorem nextLength {part : Slice} {rest : RunPlan} {condition : Prop} [Decidable condition]
    {length : Nat} (bound : rest.slice.trace.length ≤ length) :
    (nextPlan condition part rest).slice.trace.length ≤ part.trace.length + length := by
  unfold nextPlan
  split
  · change (part.trace ++ rest.slice.trace).length ≤ _
    simpa only [List.length_append] using Nat.add_le_add_left bound part.trace.length
  · exact Nat.le_add_right _ _

private theorem prefixSound {e : Env} {a : Args} {tail : RunPlan}
    (h : tail.slice.sound a) :
    (Slice.mk (startCommit e ++ tail.slice.trace) tail.slice.reads).sound a := by
  refine ⟨?_, h.2⟩
  simp only [flat, List.all_append]
  exact h.1

theorem planSound (e : Env) (a : Args) (room : Room) : (plan e a room).slice.sound a := by
  simp only [plan, widthPlan, variablePlan, sumPlan, bodyPlan, afterCounts, afterLists,
    productPlan, listPlan, rootPlan, fixedPlan]
  repeat' first
    | apply nextSound
    | exact ⟨rfl, nodeReadsField _ _⟩
    | exact ⟨rfl, nodeReadsNil _⟩
    | apply prefixSound

private theorem prefixLength (e : Env) (tail : RunPlan) {length : Nat}
    (h : tail.slice.trace.length ≤ length) :
    (startCommit e ++ tail.slice.trace).length ≤ 1 + length := by
  simpa only [List.length_append, startCommit, List.length_cons, List.length_nil] using
    (Nat.add_le_add_left h 1)

theorem planLength (e : Env) (a : Args) (room : Room) : (plan e a room).slice.trace.length ≤ 122 := by
  simp only [plan, widthPlan, variablePlan, sumPlan, bodyPlan, afterCounts, afterLists,
    productPlan, listPlan, rootPlan, fixedPlan]
  refine nextLength (length := 118) ?_
  refine nextLength (length := 113) ?_
  refine prefixLength e _ (length := 112) ?_
  refine nextLength (length := 108) ?_
  refine nextLength (length := 103) ?_
  refine nextLength (length := 101) ?_
  refine nextLength (length := 97) ?_
  refine nextLength (length := 95) ?_
  refine nextLength (length := 91) ?_
  refine nextLength (length := 89) ?_
  refine nextLength (length := 85) ?_
  refine nextLength (length := 83) ?_
  refine nextLength (length := 79) ?_
  refine nextLength (length := 77) ?_
  refine nextLength (length := 73) ?_
  refine nextLength (length := 71) ?_
  refine nextLength (length := 67) ?_
  refine nextLength (length := 65) ?_
  refine nextLength (length := 61) ?_
  refine nextLength (length := 59) ?_
  refine nextLength (length := 55) ?_
  refine nextLength (length := 53) ?_
  refine nextLength (length := 49) ?_
  refine nextLength (length := 47) ?_
  refine nextLength (length := 43) ?_
  refine nextLength (length := 41) ?_
  refine nextLength (length := 37) ?_
  refine nextLength (length := 35) ?_
  refine nextLength (length := 32) ?_
  refine nextLength (length := 29) ?_
  refine nextLength (length := 26) ?_
  refine nextLength (length := 23) ?_
  refine nextLength (length := 20) ?_
  refine nextLength (length := 17) ?_
  refine nextLength (length := 14) ?_
  refine nextLength (length := 11) ?_
  refine nextLength (length := 7) ?_
  refine nextLength (length := 5) ?_
  refine nextLength (length := 3) ?_
  refine nextLength (length := 0) ?_
  exact Nat.le_refl 0

theorem programBound : program.length = 127 := by decide

theorem flatCloses (part tail : Trace) (h : flat part = true) :
    closes 0 (part ++ tail) = closes 0 tail := by
  induction part with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨pc, inst⟩
    simp only [flat, List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at h
    rw [List.cons_append, closes, h.1.1, h.1.2]
    exact ih h.2

def fullPath (e : Env) (p : RunPlan) : Trace := p.slice.trace ++ exitTrace e p.value

theorem fullCloses {e : Env} {a : Args} {p : RunPlan} (h : p.slice.sound a) :
    closes 0 (fullPath e p) = true := by
  rw [fullPath, flatCloses _ _ h.1]
  cases p.value <;> rfl

end Lantern.Proofs.X86_64.lantern_node_size

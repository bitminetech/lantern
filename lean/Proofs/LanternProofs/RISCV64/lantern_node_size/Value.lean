import LanternProofs.RISCV64.lantern_node_size.Complete

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_node_size

open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.NodeSize Lantern.Proofs.NodeSize Lantern.Proofs.DbSize
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers

set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

theorem chosenValue (condition : Prop) [Decidable condition] (yes no : List Event) (next : RunPlan) :
    (choose condition yes no next).value = if condition then next.value else none := by
  unfold choose
  split <;> rfl

theorem guardValue (condition : Prop) [Decidable condition] (offsets : List Event) (next : RunPlan) :
    (guard condition offsets next).value = if condition then next.value else none :=
  chosenValue condition offsets offsets next

private theorem twoGuards (p q : Prop) [Decidable p] [Decidable q] (val : Option Nat) :
    (if p then (if q then val else none) else none) = if p ∧ q then val else none := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

private theorem decideProp (p : Prop) [Decidable p] : p = (decide p = true) :=
  (decide_eq_true_eq (p := p)).symm

private theorem andEquality {p q r s : Prop} (h₁ : p = r) (h₂ : q = s) :
    (p ∧ q) = (r ∧ s) := by rw [h₁, h₂]

private theorem productValue (e : Env) (a : Args) (room : Room) (field : Field)
    (start stride total : Nat) (tail : RunPlan) :
    (productPlan e a room field start stride total tail).value =
      if ((Stage.product field stride).checks room total true).all id then tail.value else none := by
  simp only [productPlan, chosenValue, guardValue, twoGuards, Stage.checks, Stage.exact,
    ite_true, ite_false, Bool.false_eq_true, id, List.cons_append, List.nil_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
  apply ite_congr
  · repeat' first
      | rfl
      | exact decideProp _
      | exact (decideProp _).symm
      | apply andEquality
  · intro _
    rfl
  · intro _
    rfl

private theorem bytesValue (e : Env) (a : Args) (room : Room) (field : Field)
    (off total : Nat) (tail : RunPlan) :
    (bytesPlan e a room field off total tail).value =
      if ((Stage.bytes field).checks room total true).all id then tail.value else none := by
  simp only [bytesPlan, chosenValue, guardValue, twoGuards, Stage.checks, Stage.exact,
    ite_true, ite_false, Bool.false_eq_true, id, List.cons_append, List.nil_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
  apply ite_congr
  · repeat' first
      | rfl
      | exact decideProp _
      | exact (decideProp _).symm
      | apply andEquality
  · intro _
    rfl
  · intro _
    rfl

private theorem rootsValue (e : Env) (a : Args) (room : Room) (total : Nat) (tail : RunPlan) :
    (rootsPlan e a (n room .dbRoots) total tail).value =
      if (Stage.roots.checks room total true).all id then tail.value else none := by
  simp only [rootsPlan, addPlan, chosenValue, guardValue, twoGuards, Stage.checks, Stage.exact, Stage.valid,
    DbSize.rootStride, ite_true, id, List.cons_append, List.nil_append, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
  apply ite_congr
  · repeat' first
      | rfl
      | exact decideProp _
      | exact (decideProp _).symm
      | apply andEquality
  · intro _
    rfl
  · intro _
    rfl

theorem planValue (e : Env) (a : Args) (room : Room) :
    (plan e a room).value = machineSize room := by
  simp only [plan, widthPlan, variablePlan, addPlan, chosenValue, guardValue, countPlan, afterCounts, afterLists,
    productValue, bytesValue, rootsValue, fixedPlan, termSize, machineSize, stages,
    List.drop_succ_cons, List.drop_zero, runStages, Stage.checks, Stage.exact, Stage.valid,
    List.cons_append, List.nil_append, ite_true, ite_false, Bool.false_eq_true, id, List.cons_append, List.nil_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    decide_eq_true_eq, show streamFixed = 88 by decide, show responseFixed = 32 by decide,
    show 95 - 7 = 88 by decide, show 39 - 7 = 32 by decide,
    show 200 + 32 + 48 = 280 by decide, rawBytesLimit, DbSize.rootStride, DbSize.slotStride,
    DbSize.fixedBytes, show fixedBytes = 6272 by decide, ite_true, ite_false, Bool.false_eq_true, id,
    Nat.add_comm, twoGuards]
  simp only [id, decide_eq_true_eq, List.all_cons, List.all_nil, Bool.and_true,
    Bool.and_eq_true, List.cons_append, List.nil_append, and_assoc, twoGuards]
  apply ite_congr
  · repeat' first
      | rfl
      | exact decideProp _
      | exact (decideProp _).symm
      | apply andEquality
  · intro _
    rfl
  · intro _
    rfl

end Lantern.Proofs.RISCV64.lantern_node_size

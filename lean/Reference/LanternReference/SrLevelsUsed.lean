import EthLib.Base.Proofs.ByteOrder
import LanternReference.Common
import EthLib.Serialization.Ssz.Merkle.Merkleize

namespace Lantern.Reference.SrLevelsUsed

open Lantern.Models Lantern.Contract EthLib.Base

/-- The caller lends one aligned output word. -/
structure Args where
  preset : Preset
  out : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) : List Nat := [a.out]

structure Entry (_ : Memory) (a : Args) : Prop where
  outAligned : a.out % 8 = 0
  outFits : Fits a.out 8

open EthLib.Serialization.Ssz (progressiveWindows)

/-- Number of active fields in the Gloas state_root_fields table. The assemblers
    reject any change in this count until the specialization is rechecked. -/
def fields := 46

def ref : Vector UInt8 8 := ByteOrder.toLE 8 (progressiveWindows (List.range fields)).length

theorem windows {α : Type} (chunks : List α) (h : chunks.length = fields) :
    (progressiveWindows chunks).length = 4 := by
  have n0 : chunks.isEmpty = false := by cases chunks <;> simp_all [fields]
  have n1 : (chunks.drop 1).isEmpty = false := by
    apply Bool.eq_false_iff.mpr
    rw [Ne,List.isEmpty_iff_length_eq_zero,List.length_drop,h]
    decide
  have n2 : (chunks.drop 5).isEmpty = false := by
    apply Bool.eq_false_iff.mpr
    rw [Ne,List.isEmpty_iff_length_eq_zero,List.length_drop,h]
    decide
  have n3 : (chunks.drop 21).isEmpty = false := by
    apply Bool.eq_false_iff.mpr
    rw [Ne,List.isEmpty_iff_length_eq_zero,List.length_drop,h]
    decide
  have n4 : chunks.drop 85 = [] := List.drop_eq_nil_of_le (by rw [h];decide)
  rw [progressiveWindows,ite_eq_right (by simp only [Bool.false_eq_true,not_false_eq_true,n0]),List.length_cons]
  change (progressiveWindows (chunks.drop 1) 1).length+1 = 4
  rw [progressiveWindows,ite_eq_right (by simp only [Bool.false_eq_true,not_false_eq_true,n1]),List.length_cons,List.drop_drop]
  change (progressiveWindows (chunks.drop 5) 2).length+1+1 = 4
  rw [progressiveWindows,ite_eq_right (by simp only [Bool.false_eq_true,not_false_eq_true,n2]),List.length_cons,List.drop_drop]
  change (progressiveWindows (chunks.drop 21) 3).length+1+1+1 = 4
  rw [progressiveWindows,ite_eq_right (by simp only [Bool.false_eq_true,not_false_eq_true,n3]),List.length_cons,List.drop_drop]
  change (progressiveWindows (chunks.drop 85) 4).length+1+1+1+1 = 4
  rw [n4,progressiveWindows]
  rfl

theorem level_count : ByteOrder.ofLE ref = 4 := by
  rw [ref,windows _ (List.length_range)]
  decide

theorem agrees {α : Type} (chunks : List α) (h : chunks.length = fields) :
    ByteOrder.ofLE ref = (progressiveWindows chunks).length := by
  rw [level_count,windows chunks h]

def spec : Spec Args where
  name := "lantern_sr_levels_used"
  entry := Entry
  readable := fun _ _ _ => False
  writable := fun _ a x => Within a.out 8 x
  state := fun _ _ _ => False
  resourceFootprint := fun _ _ _ => False
  result := fun _ a status m' => status = Status.OK ∧ HoldsU64 m' a.out (ByteOrder.ofLE ref)
  sufficient := fun _ _ => True
  secret := fun _ _ _ => False
  callees := []
  effects := fun _ _ _ es => es = []
  stackBound
    | .x86_64, _, _ => 8
    | _, _, _ => 0

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a status m' _ _ h
  have hz : status = Status.OK := h.1
  rw [hz]
  decide

abbrev ControlTrace (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry m₁ a → Entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂

end Lantern.Reference.SrLevelsUsed

import EthLib.Base.Proofs.ByteOrder
import LanternReference.Common

namespace Lantern.Reference.AppLineClear

open Lantern.Models Lantern.Contract EthLib.Base

/-- The application lends only the length field of its log ByteList. -/
structure Args where
  preset : Preset
  out : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) : List Nat := [a.out]

structure Entry (_ : Memory) (a : Args) : Prop where
  outAligned : a.out % 8 = 0
  outFits : Fits a.out 8

/-- The application buffer retains its storage. Its new logical contents are empty. -/
def ref : Vector UInt8 8 := ByteOrder.toLE 8 ByteArray.empty.size

theorem length_zero : ByteOrder.ofLE ref = 0 := by decide

def spec : Spec Args where
  name := "lantern_app_line_clear"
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

end Lantern.Reference.AppLineClear

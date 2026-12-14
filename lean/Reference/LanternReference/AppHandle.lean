import EthLib.Base.Proofs.ByteOrder
import LanternReference.SeenSize

namespace Lantern.Reference.AppHandle

open Lantern.Models Lantern.Contract EthLib.Base

inductive Kind where
  | engine
  | builder
  deriving DecidableEq

structure Args where
  preset : Preset
  view : Nat
  out : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.view, a.out]

structure Entry (_ : Memory) (a : Args) : Prop where
  viewAligned : a.view % 8 = 0
  viewFit : Fits a.view 24
  outAligned : a.out % 8 = 0
  outFits : Fits a.out 8
  disjoint : Apart a.out 8 a.view 24

/-- The engine uses relative slot zero. A builder uses its one-based slot.
The application uses a 32-bit slot number and a generation in the high half. -/
def encode (base relative generation : Nat) : Vector UInt8 8 :=
  ByteOrder.toLE 8 ((base + relative) ||| (generation <<< 32))

def ref (m : Memory) (a : Args) : Nat :=
  ByteOrder.ofLE (encode (SeenSize.ethRead m a.view 8)
    (SeenSize.ethRead m (a.view + 8) 8) (SeenSize.ethRead m (a.view + 16) 8))

def pick (m : Memory) (a : Args) :=
  (addr (u64At m a.view) + addr (u64At m (a.view + 8))) |||
    (addr (u64At m (a.view + 16)) <<< 32)

def room (m : Memory) (a : Args) := (pick m a).toNat

theorem ref_eq (m : Memory) (a : Args) : ref m a = room m a := by
  simp only [ref, encode, SeenSize.ethRead_eq, ByteOrder.ofLE_toLE]
  unfold room pick addr
  have shift : BitVec.ofNat 64 (u64At m (a.view + 16)) <<< 32 =
      BitVec.ofNat 64 (u64At m (a.view + 16) <<< 32) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (SeenSize.u64At_lt m (a.view + 16))]
  rw [← BitVec.ofNat_add, shift, ← BitVec.ofNat_or]
  rfl

def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧ HoldsU64 m' a.out (ref m a)

theorem result_iff {m : Memory} {a : Args} {status : Nat} {m' : Memory} :
    result m a status m' ↔ status = Status.OK ∧ HoldsU64 m' a.out (room m a) := by
  rw [result, ref_eq]

variable (k : Kind)

def spec : Spec Args where
  name := match k with
    | .engine => "lantern_app_engine_handle"
    | .builder => "lantern_app_builder_handle"
  entry := Entry
  readable := fun _ a x => Within a.view 24 x
  writable := fun _ a x => Within a.out 8 x
  state := fun _ _ _ => False
  resourceFootprint := fun _ _ _ => False
  result := result
  sufficient := fun _ _ => True
  secret := fun _ _ _ => False
  callees := []
  effects := fun _ _ _ es => es = []
  stackBound
    | .x86_64, _, _ => 8
    | _, _, _ => 0

theorem capacity : (spec k).CapacityRulesOutTooSmall := by
  intro m a status m' _ _ h
  have hz : status = Status.OK := h.1
  rw [hz]
  decide

abbrev ControlTrace (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry m₁ a → Entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, (spec k).readable m₁ a p → ¬(spec k).secret m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂

end Lantern.Reference.AppHandle

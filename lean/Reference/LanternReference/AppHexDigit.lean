import EthLib.Base.Hex
import LanternReference.SeenSize

namespace Lantern.Reference.AppHexDigit

open Lantern.Models Lantern.Contract

structure Args where
  preset : Preset
  view : Nat
  out : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.view, a.out]

structure Entry (m : Memory) (a : Args) : Prop where
  viewAligned : a.view % 8 = 0
  viewFit : Fits a.view 8
  outAligned : a.out % 8 = 0
  outFits : Fits a.out 8
  disjoint : Apart a.out 8 a.view 8
  byte : u64At m a.view < 256

def reference (v : Nat) : Nat :=
  ((EthLib.Base.hexValue? (Char.ofNat v) true).getD 16).toNat

def ref (m : Memory) (a : Args) := reference (SeenSize.ethRead m a.view 8)

def decodeByte (v : BitVec 64) : BitVec 64 :=
  let digit := v - 48
  let letter := (v ||| 32) - 97
  if digit < 10 then digit else if letter < 6 then letter + 10 else 16

def pick (m : Memory) (a : Args) := decodeByte (addr (u64At m a.view))

def room (m : Memory) (a : Args) := (pick m a).toNat

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem decode_eq (v : Fin 256) : reference v.val = (decodeByte (addr v.val)).toNat :=
  by decide +revert

theorem ref_eq {m : Memory} {a : Args} (he : Entry m a) : ref m a = room m a := by
  rw [ref, SeenSize.ethRead_eq]
  exact decode_eq ⟨_, he.byte⟩

def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧ HoldsU64 m' a.out (ref m a)

theorem result_iff {m : Memory} {a : Args} {status : Nat} {m' : Memory} (he : Entry m a) :
    result m a status m' ↔ status = Status.OK ∧ HoldsU64 m' a.out (room m a) := by
  rw [result, ref_eq he]

def spec : Spec Args where
  name := "lantern_app_hex_digit"
  entry := Entry
  readable := fun _ a x => Within a.view 8 x
  writable := fun _ a x => Within a.out 8 x
  state := fun _ _ _ => False
  resourceFootprint := fun _ _ _ => False
  result := result
  sufficient := fun _ _ => True
  secret := fun _ a p => Within a.view 8 p ∨ Within a.out 8 p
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

end Lantern.Reference.AppHexDigit

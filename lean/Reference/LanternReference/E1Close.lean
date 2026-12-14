import LanternReference.GetMaxPayloadGasLimit
import EthLib.Base.Proofs.ByteOrder
import LanternReference.SeenSize

namespace Lantern.Reference.E1Close

open Lantern.Models Lantern.Contract EthLib.Base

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
  outFits : Fits a.out 16
  disjoint : Apart a.out 16 a.view 8
  afterHeader : 24 ≤ u64At m a.view

/-- The caller supplies a cursor relative to the ByteList, including its
size and the two words of its PartRef. The payload starts at byte 24. -/
def ref (m : Memory) (a : Args) : Nat × Nat :=
  (24, SeenSize.ethRead m a.view 8 - 24)

def room (m : Memory) (a : Args) := u64At m a.view - 24

theorem ref_eq (m : Memory) (a : Args) : ref m a = (24, room m a) := by
  simp only [ref,room,SeenSize.ethRead_eq,u64At]

theorem lengthEq {m : Memory} {a : Args} (he : Entry m a) :
    addr (u64At m a.view) + (-24#64) = addr (room m a) := by
  have eq : u64At m a.view = room m a + 24 := (Nat.sub_add_cancel he.afterHeader).symm
  rw [eq,show addr (room m a + 24) = addr (room m a) + addr 24 from BitVec.ofNat_add ..,BitVec.add_assoc]
  exact BitVec.add_zero _

theorem lengthBound (m : Memory) (a : Args) : room m a < 2^64 := by
  have := SeenSize.u64At_lt m a.view
  unfold room
  omega

theorem Entry.first {m : Memory} {a : Args} (he : Entry m a) : Fits a.out 8 := by
  have := he.outFits
  unfold Fits at *
  omega

theorem Entry.second {m : Memory} {a : Args} (he : Entry m a) : Fits (a.out+8) 8 := by
  have := he.outFits
  unfold Fits at *
  omega

theorem Entry.lengthAligned {m : Memory} {a : Args} (he : Entry m a) : (a.out+8)%8 = 0 := by
  simp [he.outAligned]

theorem left {p : Address} {a : Args} (h : Within a.out 8 p) : Within a.out 16 p := by
  unfold Within at *
  omega

theorem right {p : Address} {a : Args} (h : Within (a.out+8) 8 p) : Within a.out 16 p := by
  unfold Within at *
  omega

theorem retained {before after : Memory} {a : Args} {v : Nat}
    (hf : Fits a.out 8) (h : HoldsU64 before a.out v)
    (keep : ∀ p, ¬Within (a.out+8) 8 p → after p = before p) : HoldsU64 after a.out v := by
  refine ⟨h.1, Eq.trans (GetMaxPayloadGasLimit.u64At_congr ?_) h.2⟩
  intro i hi
  apply keep
  unfold Fits at hf
  unfold Within
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧ HoldsU64 m' a.out (ref m a).1 ∧ HoldsU64 m' (a.out+8) (ref m a).2

def spec : Spec Args where
  name := "lantern_e1_close"
  entry := Entry
  readable := fun _ a x => Within a.view 8 x
  writable := fun _ a x => Within a.out 16 x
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

end Lantern.Reference.E1Close

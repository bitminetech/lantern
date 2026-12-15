import LanternReference.SeenSize
import LanternReference.GetMaxPayloadGasLimit
import EthLib.Consensus.Types

namespace Lantern.Reference.NodePayloadRetry

open Lantern.Models Lantern.Contract
open EthLib.Consensus (Slot)

structure Args where
  preset : Preset
  slot : Nat
  block : Nat
  status : Nat
  envelope : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.slot,a.block]

structure Entry (m : Memory) (a : Args) : Prop where
  slotFit : Fits a.slot 8
  slotAligned : a.slot % 8 = 0
  blockFit : Fits a.block 248
  aligned : a.block % 8 = 0
  apart : Apart a.block 248 a.slot 8
  statusEq : u64At m (a.block+88) = a.status
  envelopeEq : u64At m (a.block+224) = a.envelope

def Writable (a : Args) := Within a.block 248
def Readable (a : Args) (q : Address) := Within a.slot 8 q ∨ Writable a q

/-- The slot is the caller's current store slot, decoded in ETHLIB's u64 layout. -/
def nextSlot (m : Memory) (a : Args) : Slot := UInt64.ofNat (SeenSize.ethRead m a.slot 8) + 1

/-- Lantern's engine retry policy. The block takes precedence over its envelope. -/
def ref (m : Memory) (a : Args) : Option (Nat × Nat × Slot) :=
  if SeenSize.ethRead m (a.block+88) 8 = 8 then some (88,7,nextSlot m a)
  else if SeenSize.ethRead m (a.block+224) 8 = 4 then some (224,3,nextSlot m a)
  else none

theorem retryEq (m : Memory) (a : Args) :
    addr (u64At m a.slot) + 1#64 = addr (nextSlot m a).toNat := by
  rw [nextSlot,SeenSize.ethRead_eq,UInt64.toNat_add,UInt64.toNat_ofNat']
  apply BitVec.eq_of_toNat_eq
  simp only [addr, BitVec.toNat_add, BitVec.toNat_ofNat, UInt64.toNat_one]
  change _ = ((_ % 2^64 + 1) % 2^64) % 2^64
  rw [Nat.mod_mod]
  rfl

theorem casesEq {m : Memory} {a : Args} (he : Entry m a) :
    ref m a = if a.status = 8 then some (88,7,nextSlot m a)
      else if a.envelope = 4 then some (224,3,nextSlot m a) else none := by
  rw [ref,SeenSize.ethRead_eq,SeenSize.ethRead_eq,← he.statusEq,← he.envelopeEq]
  rfl

theorem testEq {m : Memory} {p n : Nat} (eq : u64At m p = n) (k : Nat) (bound : k < 2^64) :
    addr n - addr k = 0#64 ↔ n = k := by
  have h := GetMaxPayloadGasLimit.u64At_lt m p
  rw [eq] at h
  rw [show addr n - addr k = 0#64 ↔ addr n = addr k by bv_omega,← BitVec.toNat_inj,
    BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt h,Nat.mod_eq_of_lt bound]

theorem blockEq {m : Memory} {a : Args} (he : Entry m a) :
    addr a.status - 8#64 = 0#64 ↔ a.status = 8 := testEq he.statusEq 8 (by decide)

theorem envelopeEq {m : Memory} {a : Args} (he : Entry m a) :
    addr a.envelope - 4#64 = 0#64 ↔ a.envelope = 4 := testEq he.envelopeEq 4 (by decide)

theorem fitAt {m : Memory} {a : Args} (he : Entry m a) {d : Nat} (hd : d+8 ≤ 248) :
    Fits (a.block+d) 8 := by have := he.blockFit;unfold Fits at *;omega

theorem allow {a : Args} {d : Nat} (hd : d+8 ≤ 248) (q : Address) (h : Within (a.block+d) 8 q) :
    Writable a q := by unfold Writable Within;unfold Within at h;omega

def result (m : Memory) (a : Args) (status : Nat) (f : Memory) :=
  status = Status.OK ∧ match ref m a with
    | none => f = m
    | some (d,v,t) => HoldsU64 f (a.block+d) v ∧ HoldsU64 f (a.block+128) t.toNat ∧
        ∀ q, ¬Within (a.block+d) 8 q → ¬Within (a.block+128) 8 q → f q = m q

def Post (m : Memory) (a : Args) (status : Nat) (f : Memory) :=
  result m a status f ∧ ∀ q, ¬Writable a q → f q = m q

variable {m f g : Memory} {a : Args} {p v : Nat}

structure Write (m : Memory) (p v : Nat) (f : Memory) : Prop where
  holds : HoldsU64 f p v
  frame : ∀ q, ¬Within p 8 q → f q = m q

theorem Write.keep (w : Write m p v f) {t x : Nat} (old : HoldsU64 m t x)
    (ht : Fits t 8) (apart : Apart t 8 p 8) : HoldsU64 f t x := by
  refine ⟨old.1,Eq.trans (GetMaxPayloadGasLimit.u64At_congr ?_) old.2⟩
  intro j hj
  apply w.frame
  unfold Fits Within Apart at *
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

theorem unchanged (he : Entry m a) (hb : a.status ≠ 8) (hen : a.envelope ≠ 4) :
    Post m a 0 m := by
  refine ⟨⟨rfl,?_⟩,fun _ _ => rfl⟩
  rw [casesEq he,ite_eq_right hb,ite_eq_right hen]

theorem slotPreserved (he : Entry m a) {d : Nat} (hd : d+8 ≤ 248)
    (w : Write m (a.block+d) v f) : u64At f a.slot = u64At m a.slot := by
  apply GetMaxPayloadGasLimit.u64At_congr
  intro j hj
  apply w.frame
  have := he.apart
  have := he.slotFit
  unfold Fits Within Apart at *
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

theorem updated (he : Entry m a) {d : Nat} (hd : d = 88 ∨ d = 224)
    (chosen : ref m a = some (d,v,nextSlot m a))
    (w : Write m (a.block+d) v f) (u : Write f (a.block+128) (nextSlot m a).toNat g) :
    Post m a 0 g := by
  have keep (q) (h : ¬Within (a.block+d) 8 q) (k : ¬Within (a.block+128) 8 q) :=
    (u.frame q k).trans (w.frame q h)
  refine ⟨⟨rfl,?_⟩,fun q hq => keep q (fun h => hq (allow (by omega) q h))
    (fun h => hq (allow (by decide) q h))⟩
  rw [chosen]
  exact ⟨u.keep w.holds (fitAt he (by omega)) (by unfold Apart;omega),u.holds,keep⟩

def spec : Spec Args where
  name := "lantern_node_payload_retry"
  entry := Entry
  readable := fun _ => Readable
  writable := fun _ => Writable
  state := fun _ a => Writable a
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
  change result m a status m' at h
  unfold result at h
  rw [h.1]; decide

abbrev ControlTrace (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry m₁ a → Entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂

end Lantern.Reference.NodePayloadRetry

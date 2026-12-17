import LanternReference.DbLayout
import LanternReference.EpochReset
import LanternReference.AppendPendingDeposit

namespace Lantern.Reference.DbInit

open Lantern.Models Lantern.Contract
export EpochReset (Write)
export AppendPendingDeposit (readCongr)

structure Args where
  preset : Preset
  room : Nat
  slot : Nat
  db : Nat
  extent : Nat
  slots : Nat
  roots : Nat
  first : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.room,a.slot,a.db]

structure Entry (m : Memory) (a : Args) : Prop where
  roomFit : Fits a.room 16
  slotFit : Fits a.slot 8
  dbFit : Fits a.db a.extent
  roomAligned : a.room % 8 = 0
  slotAligned : a.slot % 8 = 0
  dbAligned : a.db % 8 = 0
  roomApart : Apart a.db a.extent a.room 16
  slotApart : Apart a.db a.extent a.slot 8
  header : 8 ≤ a.extent
  sizeEq : u64At m a.db = a.extent
  slotsEq : u64At m a.room = a.slots
  rootsEq : u64At m (a.room+8) = a.roots
  firstEq : u64At m a.slot = a.first

def Readable (a : Args) (q : Address) :=
  Within a.room 16 q ∨ Within a.slot 8 q ∨ Within a.db 8 q

def Writable (a : Args) (q : Address) := Within a.db a.extent q

def need (a : Args) := DbSize.exactSize a.slots a.roots
def valid (a : Args) := DbSize.accepts a.slots a.roots
instance (a : Args) : Decidable (valid a) := inferInstanceAs (Decidable (DbSize.accepts a.slots a.roots))
def layout (a : Args) := DbLayout.parts a.slots a.roots

/-- The capacity computation uses DbSize's pinned ETHLIB checked multiplication and addition. -/
def checked (a : Args) := DbSize.checkedSize (UInt64.ofNat a.slots) (UInt64.ofNat a.roots)

def outcome (a : Args) : Nat :=
  match checked a with
  | .error _ => Status.INVALID_OVERFLOW
  | .ok bytes => if a.extent < bytes.toNat then Status.BUFFER_TOO_SMALL else Status.OK

structure Header (a : Args) (f : Memory) : Prop where
  size : HoldsU64 f a.db a.extent
  first : HoldsU64 f (a.db+8) a.first
  stop : HoldsU64 f (a.db+16) a.first
  slotsOffset : HoldsU64 f (a.db+24) (layout a).slotsOffset
  slotsCount : HoldsU64 f (a.db+32) (layout a).slotsCount
  rootsOffset : HoldsU64 f (a.db+40) (layout a).rootsOffset
  rootsCount : HoldsU64 f (a.db+48) (layout a).rootsCount

/-- The block count and both tables start empty. Preserve excess capacity. -/
def result (m : Memory) (a : Args) (status : Nat) (f : Memory) : Prop :=
  status = outcome a ∧
  if status = 0 then
    (layout a).wellFormed a.extent ∧ Header a f ∧
    (∀ q, Within (a.db+56) (need a-56) q → f q = 0) ∧
    (∀ q, ¬Within (a.db+8) (need a-8) q → f q = m q)
  else f = m

def Post (m : Memory) (a : Args) (status : Nat) (f : Memory) :=
  result m a status f ∧ ∀ q, ¬Writable a q → f q = m q

def spec : Spec Args where
  name := "lantern_db_init"
  entry := Entry
  readable := fun _ a => Readable a
  writable := fun _ a => Writable a
  state := fun _ _ _ => False
  resourceFootprint := fun _ _ _ => False
  result := result
  sufficient := fun _ a => valid a → need a ≤ a.extent
  secret := fun _ _ _ => False
  callees := []
  effects := fun _ _ _ es => es = []
  stackBound
    | .x86_64, _, _ => 8
    | _, _, _ => 0

variable {m : Memory} {a : Args}

theorem Entry.bounds (he : Entry m a) :
    a.db+a.extent ≤ 2^64 ∧ a.room+16 ≤ 2^64 ∧ a.slot+8 ≤ 2^64 ∧ 8 ≤ a.extent ∧
    a.extent < 2^64 ∧ a.slots < 2^64 ∧ a.roots < 2^64 ∧ a.first < 2^64 := by
  refine ⟨he.dbFit,he.roomFit,he.slotFit,he.header,?_,?_,?_,?_⟩
  · rw [← he.sizeEq];exact DbSize.u64At_lt _ _
  · rw [← he.slotsEq];exact DbSize.u64At_lt _ _
  · rw [← he.rootsEq];exact DbSize.u64At_lt _ _
  · rw [← he.firstEq];exact DbSize.u64At_lt _ _

theorem Entry.status (he : Entry m a) :
    outcome a = if valid a then (if a.extent < need a then 1 else 0) else 4 := by
  have hb := he.bounds
  unfold outcome checked
  rw [DbSize.checkedSize_eq,UInt64.toNat_ofNat',UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt (by omega : a.slots < 2^64),Nat.mod_eq_of_lt (by omega : a.roots < 2^64)]
  by_cases ok : valid a
  · have h : a.roots.isPowerOfTwo ∧ DbSize.exactSize a.slots a.roots < 2^64 := ok
    rw [ite_eq_left h,ite_eq_left ok]
    simp only [UInt64.toNat_ofNat',Nat.mod_eq_of_lt h.2]
    rfl
  · have h : ¬ (a.roots.isPowerOfTwo ∧ DbSize.exactSize a.slots a.roots < 2^64) := ok
    rw [ite_eq_right h,ite_eq_right ok]
    rfl

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a s f he enough h
  have eq : s = outcome a := h.1
  rw [eq,Entry.status he]
  by_cases ok : valid a
  · rw [ite_eq_left ok,ite_eq_right (Nat.not_lt.mpr (enough ok))]
    decide
  · rw [ite_eq_right ok];decide

abbrev ControlTrace (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry m₁ a → Entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂

end Lantern.Reference.DbInit

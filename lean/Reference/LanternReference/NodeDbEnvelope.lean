import LanternReference.GetMaxPayloadGasLimit
import EthLib.Base.Proofs.ByteOrder
import LanternReference.SeenSize

namespace Lantern.Reference.NodeDbEnvelope

open Lantern.Models Lantern.Contract EthLib.Base

set_option maxHeartbeats 1500000

/-- The descriptors and the requested slot are public. The value field
records the selected DbSlot envelope word only for a live slot. -/
structure Args where
  preset : Preset
  table : Nat
  query : Nat
  out : Nat
  extent : Nat
  first : Nat
  stop : Nat
  slots : Nat
  slot : Nat
  value : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.table,a.query,a.out]

def Readable (a : Args) (p : Address) :=
  Within a.table a.extent p ∨ Within a.query 8 p

def Args.off (a : Args) := a.slots + (a.slot-a.first)*104
def Args.row (a : Args) := a.table + a.off
def Args.live (a : Args) := a.first ≤ a.slot ∧ a.slot < a.stop

structure Entry (m : Memory) (a : Args) : Prop where
  tableAligned : a.table % 8 = 0
  tableFit : Fits a.table a.extent
  queryAligned : a.query % 8 = 0
  queryFit : Fits a.query 8
  outAligned : a.out % 8 = 0
  outFits : Fits a.out 8
  apartTable : Apart a.out 8 a.table a.extent
  apartQuery : Apart a.out 8 a.query 8
  header : 64 ≤ a.extent
  firstEq : u64At m (a.table+8) = a.first
  stopEq : u64At m (a.table+16) = a.stop
  slotsEq : u64At m (a.table+24) = a.slots
  slotEq : u64At m a.query = a.slot
  slotsAligned : a.slots % 8 = 0
  room : (a.stop-a.first)*104 + a.slots ≤ a.extent
  valueEq : a.live → u64At m (a.row+96) = a.value

/-- Lantern encodes the envelope file offset plus one in the database.
The top bit tags the record and the segment starts at bit 44. -/
def recordId (slot word : Nat) : Nat :=
  if word = 0 then 0 else
    ((addr (word-1)) ||| ((addr slot >>> 13) <<< 44) ||| (1#64 <<< 63)).toNat

/-- The same little-endian decoder as DbFindRoot, applied to the slot index. -/
def ref (m : Memory) (a : Args) : Nat :=
  let read := fun p => SeenSize.ethRead m p 8
  let slot := read a.query
  let first := read (a.table+8)
  if slot < first then 0 else
  if read (a.table+16) ≤ slot then 0 else
    let row := a.table + (read (a.table+24) + (slot-first)*104)
    recordId slot (read (row+96))

variable {m : Memory} {a : Args}

theorem Entry.bounds (he : Entry m a) :
    a.slot < 2^64 ∧ a.first < 2^64 ∧ a.stop < 2^64 ∧ a.slots < 2^64 := by
  rw [← he.slotEq,← he.firstEq,← he.stopEq,← he.slotsEq]
  exact ⟨SeenSize.u64At_lt ..,SeenSize.u64At_lt ..,SeenSize.u64At_lt ..,SeenSize.u64At_lt ..⟩

theorem Entry.inside (he : Entry m a) (live : a.live) :
    a.off+104 ≤ a.extent ∧ a.off % 8 = 0 ∧ a.value < 2^64 := by
  have hs := he.slotsAligned
  have hr := he.room
  rw [← he.valueEq live]
  unfold Args.off
  unfold Args.live at live
  exact ⟨by omega,by omega,SeenSize.u64At_lt ..⟩

theorem reference (he : Entry m a) : ref m a =
    if a.slot < a.first then 0 else if a.stop ≤ a.slot then 0 else recordId a.slot a.value := by
  simp only [ref,SeenSize.ethRead_eq,← show ∀ p, u64At m p = readLE m p 8 from fun _ => rfl,
    he.slotEq,he.firstEq,he.stopEq,he.slotsEq]
  split
  · rfl
  split
  · rfl
  exact congrArg (recordId a.slot) (he.valueEq (by unfold Args.live;omega))

theorem refBound (m : Memory) (a : Args) : ref m a < 2^64 := by
  unfold ref
  dsimp only
  split
  · decide
  split
  · decide
  unfold recordId
  split
  · decide
  · exact BitVec.isLt _

def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧ HoldsU64 m' a.out (ref m a)

def spec : Spec Args where
  name := "lantern_node_db_envelope"
  entry := Entry
  readable := fun _ a x => Readable a x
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

end Lantern.Reference.NodeDbEnvelope

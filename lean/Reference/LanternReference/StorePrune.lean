import LanternReference.Ancestor
import LanternReference.ConsensusEquality
import LanternReference.SeenSize

namespace Lantern.Reference.StorePrune

open Lantern.Models Lantern.Contract

/-- The two buffers carry their own lengths. Counts and offsets in the
argument model are checked against the live headers at entry. -/
structure Args where
  preset : Preset
  store : Nat
  scratch : Nat
  extent : Nat
  room : Nat
  blocks : Nat
  valOffset : Nat
  validators : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.store,a.scratch]
abbrev missing := Ancestor.missing
abbrev stride := StoreSize.nodeStride
abbrev fixed := StoreSize.fixedBytes
def base (a : Args) := a.store + fixed
def row (a : Args) (i : Nat) := base a + i * stride a.preset
def voter (a : Args) (i : Nat) := a.store + a.valOffset + i*32
def required (a : Args) := 1048576 + 24 + 8*a.blocks
def boundary (a : Args) := a.room / 8 * 8
def table (a : Args) := a.scratch + boundary a - 8*a.blocks
def cell (a : Args) (i : Nat) := table a + 8*i
def parent (m : Memory) (a : Args) (i : Nat) := u64At m (row a i+80)
def payloadParent (m : Memory) (a : Args) (i : Nat) := u64At m (row a i+264)
def latest (m : Memory) (a : Args) (i : Nat) := u64At m (voter a i+8)
def root (m : Memory) (a : Args) (i : Nat) := ConsensusEquality.root m (row a i)
def finalized (m : Memory) (a : Args) := ConsensusEquality.root m (a.store+72)

structure Entry (m : Memory) (a : Args) : Prop where
  storeFit : Fits a.store a.extent
  scratchFit : Fits a.scratch a.room
  storeAligned : a.store%8 = 0
  scratchAligned : a.scratch%8 = 0
  apart : Apart a.store a.extent a.scratch a.room
  header : 8 ≤ a.room
  capacity : u64At m a.scratch = a.room
  size : u64At m a.store = a.extent
  start : u64At m (a.store+264) = fixed
  count : u64At m (a.store+272) = a.blocks
  offset : u64At m (a.store+280) = a.valOffset
  votes : u64At m (a.store+288) = a.validators
  aligned : a.valOffset%8 = 0
  blocksFit : row a a.blocks ≤ voter a 0
  votersFit : voter a a.validators ≤ a.store+a.extent
  order : ∀ i < a.blocks, parent m a i = missing ∨ parent m a i < i
  links : ∀ i < a.blocks, payloadParent m a i = missing ∨ payloadParent m a i < a.blocks

def find (m : Memory) (a : Args) : Nat → Option Nat
  | 0 => none
  | n+1 => if root m a n = finalized m a then some n else find m a n

/-- The retained set is defined by reachability, independently of the
temporary index array. Every non-sentinel edge strictly decreases. -/
def reaches (m : Memory) (a : Args) (f : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | fuel+1, i =>
    if i = f then true
    else if parent m a i = missing then false
    else reaches m a f fuel (parent m a i)

def keep (m : Memory) (a : Args) (f i : Nat) := reaches m a f (i+1) i

def rank (m : Memory) (a : Args) (f : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => rank m a f i + if keep m a f i then 1 else 0

def remap (m : Memory) (a : Args) (f i : Nat) :=
  if i < a.blocks then
    if keep m a f i then rank m a f i else missing
  else i

def Readable (a : Args) (q : Address) :=
  Within a.store a.extent q ∨ Within a.scratch 8 q ∨
    (required a ≤ a.room ∧ Within (table a) (8*a.blocks) q)

def Changed (a : Args) (count : Nat) (q : Address) :=
  Within (a.store+272) 8 q ∨ Within (base a) (count * stride a.preset) q ∨
  ∃ i, i < a.validators ∧ Within (voter a i+8) 8 q

def Writable (a : Args) (q : Address) :=
  required a ≤ a.room ∧ (Changed a a.blocks q ∨ Within (table a) (8*a.blocks) q)

/-- Compare every word of each retained node, including roots, payload
votes and padding. Only the two links are renumbered. -/
def Relocated (m b : Memory) (a : Args) (f i : Nat) :=
  ∀ off, off%8 = 0 → off+8 ≤ stride a.preset →
    u64At b (row a (rank m a f i)+off) =
      if off = 80 then (if i = f then missing else remap m a f (parent m a i))
      else if off = 264 then remap m a f (payloadParent m a i)
      else u64At m (row a i+off)

def Compact (m b : Memory) (a : Args) (f : Nat) :=
  u64At b (a.store+272) = rank m a f a.blocks ∧
  (∀ i, i < a.blocks → keep m a f i → Relocated m b a f i) ∧
  (∀ i, i < a.validators → latest b a i = remap m a f (latest m a i)) ∧
  (∀ q, Within a.store a.extent q → ¬Changed a (rank m a f a.blocks) q → b q = m q)

/-- Neither argument changes on failure. The private call stack is framed
separately by the machine contract, including the eleven saved registers. -/
def Unchanged (m b : Memory) (a : Args) :=
  ∀ q, Within a.store a.extent q ∨ Within a.scratch a.room q → b q = m q

def result (m : Memory) (a : Args) (status : Nat) (b : Memory) :=
  if required a ≤ a.room then
    match find m a a.blocks with
    | none => status = Status.INVALID_UNKNOWN_BLOCK ∧ Unchanged m b a
    | some f => status = Status.OK ∧ Compact m b a f
  else status = Status.BUFFER_TOO_SMALL ∧ Unchanged m b a

def budget (a : Args) := 128 + 512*a.blocks + 16*a.validators

def spec : Spec Args where
  name := "lantern_store_prune"
  entry := Entry
  readable := fun _ a => Readable a
  writable := fun _ a => Writable a
  state := fun _ a => Within a.store a.extent
  resourceFootprint := fun _ _ _ => False
  result := result
  sufficient := fun _ a => required a ≤ a.room
  secret := fun _ _ _ => False
  callees := []
  effects := fun _ _ _ es => es = []
  stackBound := fun _ _ _ => 96

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a st b _ sufficient h
  change required a ≤ a.room at sufficient
  change result m a st b at h
  rw [result,ite_eq_left sufficient] at h
  split at h <;> rw [h.1] <;> decide

end Lantern.Reference.StorePrune

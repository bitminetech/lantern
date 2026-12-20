import LanternReference.BoostApplies
import EthLib.Consensus.ForkChoice.Head

namespace Lantern.Reference.AttestationScore

open Lantern.Models Lantern.Contract

structure Args where
  preset : Preset
  fork : Fork
  store : Nat
  query : Nat
  out : Nat
  extent : Nat
  nodes : Nat
  validators : Nat
  valOffset : Nat
  target : Nat
  deriving DecidableEq, Repr

def budget (a : Args) := 32 + a.validators * (64 + 10 * a.nodes)
def argsList (a : Args) := [a.store, a.query, a.out]
abbrev stride := StoreSize.nodeStride
def base (a : Args) := a.store + Ancestor.start
def offset (a : Args) (i : Nat) := i * stride a.preset
def node (a : Args) (i : Nat) := base a + offset a i
def member (a : Args) (i : Nat) := a.store + a.valOffset + i * 32
def Readable (a : Args) (p : Address) := Within a.store a.extent p ∨ Within a.query 16 p
def Writable (a : Args) (p : Address) := Within a.out 8 p

abbrev missing := Ancestor.missing
def selector (m : Memory) (a : Args) := u64At m (a.query+8)
def flags (m : Memory) (a : Args) (i : Nat) := u64At m (member a i+24)
def active (m : Memory) (a : Args) (i : Nat) := flags m a i &&& 3
def present (m : Memory) (a : Args) (i : Nat) := flags m a i &&& 8
def balance (m : Memory) (a : Args) (i : Nat) := u64At m (member a i+16)
def latest (m : Memory) (a : Args) (i : Nat) := u64At m (member a i+8)
def messageSlot (m : Memory) (a : Args) (i : Nat) := u64At m (member a i)
def height (m : Memory) (a : Args) (j : Nat) := u64At m (node a j+64)
def parent (m : Memory) (a : Args) (j : Nat) := u64At m (node a j+80)
def invalid (m : Memory) (a : Args) (j : Nat) := u64At m (node a j+208)
def inherited (m : Memory) (a : Args) (j : Nat) := u64At m (node a j+256)
def payloadParent (m : Memory) (a : Args) (j : Nat) := u64At m (node a j+264)
def targetSlot (m : Memory) (a : Args) := height m a a.target

/-- The caller lends both arrays and the two query words. A target is an
offset from the first block. Selector 3 requests the pre-Gloas rules. -/
structure Entry (m : Memory) (a : Args) : Prop where
  storeFit : Fits a.store a.extent
  storeAligned : a.store % 8 = 0
  queryFit : Fits a.query 16
  queryAligned : a.query % 8 = 0
  outFit : Fits a.out 8
  outAligned : a.out % 8 = 0
  apartStore : Apart a.out 8 a.store a.extent
  apartQuery : Apart a.out 8 a.query 16
  extent : u64At m a.store = a.extent
  blocks : u64At m (a.store+264) = Ancestor.start
  count : u64At m (a.store+272) = a.nodes
  vals : u64At m (a.store+280) = a.valOffset
  size : u64At m (a.store+288) = a.validators
  aligned : a.valOffset % 8 = 0
  room : node a a.nodes ≤ member a 0
  endFits : member a a.validators ≤ a.store + a.extent
  live : a.target < a.nodes
  requested : u64At m a.query = offset a a.target
  mode : if a.fork = .gloas then selector m a ≤ 2 else selector m a = 3
  order : ∀ j < a.nodes, parent m a j = missing ∨ parent m a j < j
  votes : ∀ i < a.validators, latest m a i = missing ∨ latest m a i < a.nodes
  links : ∀ j < a.nodes, payloadParent m a j = missing ∨ payloadParent m a j < a.nodes
  edges : ∀ j < a.nodes, a.fork = .gloas → parent m a j ≠ missing → inherited m a j ≤ 2

inductive Answer where
  | ok (v : Nat)
  | overflow
  | unknown
  deriving DecidableEq, Repr

def Answer.status : Answer → Nat
  | .unknown => Status.INVALID_UNKNOWN_BLOCK
  | .overflow => Status.INVALID_OVERFLOW
  | .ok _ => Status.OK

def Answer.value : Answer → Option Nat
  | .ok v => some v
  | _ => none

/-- Walk back to the target height. The stored order bounds the number
of parent lookups, including a missing parent. -/
def walk (m : Memory) (a : Args) : Nat → Nat → Nat → Option Bool
  | 0, _, _ => none
  | n+1, j, p =>
    if height m a j ≤ targetSlot m a then
      some (decide (j = a.target ∧ (2 ≤ selector m a ∨ selector m a = p)))
    else if parent m a j = missing then none
    else walk m a n (parent m a j) (inherited m a j)

/-- In the optimistic store, invalidated payload branches do not vote.
Before Gloas payload status is ignored by the ancestor test. -/
def vote (m : Memory) (a : Args) (i : Nat) : Option Bool :=
  let j := latest m a i
  if active m a i ≠ 1 then some false
  else if j = missing then some false
  else if selector m a = 3 then
    if invalid m a j = 1 then some false else walk m a a.nodes j 1
  else if payloadParent m a j ≠ missing ∧ invalid m a (payloadParent m a j) = 1 then some false
  else if messageSlot m a i ≤ height m a j then walk m a a.nodes j 2
  else if present m a i = 0 then walk m a a.nodes j 0
  else if invalid m a j = 1 then some false else walk m a a.nodes j 1

def finish (w : Nat) : Answer := if w < 2^64 then .ok w else .overflow

/-- As in ETHLIB scoreFromTally, an unknown ancestor takes priority over
conversion of the final mathematical sum to Gwei. -/
def tally (m : Memory) (a : Args) : Nat → Nat → Nat → Answer
  | 0, _, w => finish w
  | n+1, i, w =>
    match vote m a i with
    | none => .unknown
    | some true => tally m a n (i+1) (w + balance m a i)
    | some false => tally m a n (i+1) w

def ref (m : Memory) (a : Args) := tally m a a.validators 0 0

def result (m : Memory) (a : Args) (status : Nat) (f : Memory) :=
  status = (ref m a).status ∧
    (∀ v, (ref m a).value = some v → v < 2^64 ∧ HoldsU64 f a.out v) ∧
    (status ≠ 0 → ∀ x, Writable a x → f x = m x)

def spec : Spec Args where
  name := "lantern_attestation_score"
  entry := Entry
  readable := fun _ a => Readable a
  writable := fun _ a => Writable a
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
  intro m a s f _ _ h
  have hs : s = (ref m a).status := h.1
  rw [hs]
  cases ref m a <;> simp only [Answer.status] <;> decide

end Lantern.Reference.AttestationScore

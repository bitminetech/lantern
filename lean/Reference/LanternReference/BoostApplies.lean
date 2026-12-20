import LanternReference.Ancestor
import LanternReference.CommitteeFraction

namespace Lantern.Reference.BoostApplies

open Lantern.Models Lantern.Contract
open EthLib.Base
open EthLib.Consensus (Gwei Slot ValidatorIndex)

structure Args where
  preset : Preset
  store : Nat
  parent : Nat
  scores : Nat
  out : Nat
  extent : Nat
  nodes : Nat
  validators : Nat
  valOffset : Nat
  deriving DecidableEq, Repr

def budget (a : Args) := 48 + 16*a.validators + 18*a.nodes
def argsList (a : Args) := [a.store, a.parent, a.scores, a.out]
abbrev stride := StoreSize.nodeStride
def node (a : Args) (i : Nat) := a.store + Ancestor.start + i * stride a.preset
def member (a : Args) (i : Nat) := a.store + a.valOffset + i * 32
def Readable (a : Args) (p : Address) := Within a.store a.extent p ∨ Within a.scores 16 p
def Writable (a : Args) (p : Address) := Within a.out 8 p

/-- The parent is borrowed from the live block array. The two words of the
score argument come from calculateCommitteeFraction and getAttestationScore.
The projection accepts every u64 score pair and every combination of flags. -/
structure Entry (m : Memory) (a : Args) : Prop where
  storeFit : Fits a.store a.extent
  storeAligned : a.store % 8 = 0
  scoresFit : Fits a.scores 16
  scoresAligned : a.scores % 8 = 0
  outFit : Fits a.out 8
  outAligned : a.out % 8 = 0
  apartStore : Apart a.out 8 a.store a.extent
  apartScores : Apart a.out 8 a.scores 16
  extent : u64At m a.store = a.extent
  blocks : u64At m (a.store+264) = Ancestor.start
  count : u64At m (a.store+272) = a.nodes
  vals : u64At m (a.store+280) = a.valOffset
  size : u64At m (a.store+288) = a.validators
  aligned : a.valOffset % 8 = 0
  room : node a a.nodes ≤ member a 0
  endFits : member a a.validators ≤ a.store + a.extent
  live : ∃ i, i < a.nodes ∧ a.parent = node a i

def threshold (m : Memory) (a : Args) := u64At m a.scores
def score (m : Memory) (a : Args) := u64At m (a.scores+8)
def flags (m : Memory) (a : Args) (i : Nat) := u64At m (member a i+24) &&& 22
def balance (m : Memory) (a : Args) (i : Nat) := u64At m (member a i+16)
def timely (m : Memory) (p : Nat) := u64At m (p+168) &&& 2
def slot (m : Memory) (p : Nat) := u64At m (p+64)
def proposer (m : Memory) (p : Nat) := u64At m (p+72)

inductive Answer where
  | applyBoost
  | suppress
  | invalidIndex
  | overflow
  deriving DecidableEq, Repr

def Answer.status : Answer → Nat
  | .invalidIndex => Status.INVALID_VALIDATOR_INDEX
  | .overflow => Status.INVALID_OVERFLOW
  | _ => Status.OK

def Answer.value : Answer → Option Nat
  | .applyBoost => some 1
  | .suppress => some 0
  | _ => none

/-- Project ETHLIB's early equivocation test to the PTC bit and the parent
row. Block identity here is the unique store position of a root. -/
def early (m : Memory) (a : Args) (p : Nat) :=
  p ≠ a.parent ∧ timely m p ≠ 0 ∧ proposer m p = proposer m a.parent ∧ slot m p = slot m a.parent

instance (m : Memory) (a : Args) (p : Nat) : Decidable (early m a p) := by
  unfold early
  infer_instance

def scan (m : Memory) (a : Args) : Nat → Nat → Answer
  | 0, _ => .applyBoost
  | n+1, i => if early m a (node a i) then .suppress else scan m a n (i+1)

/-- The checked accumulation of effective balances for the cached, distinct
equivocators of the parent slot. The first bad store row determines the
failure of this helper. -/
def weigh (m : Memory) (a : Args) : Nat → Nat → Nat → Answer
  | 0, _, w => if w < threshold m a then scan m a a.nodes 0 else .applyBoost
  | n+1, i, w =>
    if flags m a i = 18 then .invalidIndex
    else if flags m a i = 22 then
      match Uint64.addChecked (UInt64.ofNat w) (UInt64.ofNat (balance m a i)) with
      | .error _ => .overflow
      | .ok total => weigh m a n (i+1) total.toNat
    else weigh m a n (i+1) w

def ref (m : Memory) (a : Args) := weigh m a a.validators 0 (score m a)

def result (m : Memory) (a : Args) (status : Nat) (f : Memory) :=
  status = (ref m a).status ∧
    (∀ v, (ref m a).value = some v → v ≤ 1 ∧ HoldsU64 f a.out v) ∧
    (status ≠ 0 → ∀ x, Writable a x → f x = m x)

def spec : Spec Args where
  name := "lantern_boost_applies"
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
  cases ref m a <;> decide

theorem weigh_step (m : Memory) (a : Args) (n i w : Nat) (hw : w < 2^64) :
    weigh m a (n+1) i w =
      if flags m a i = 18 then .invalidIndex
      else if flags m a i = 22 then
        if w + balance m a i < 2^64 then weigh m a n (i+1) (w + balance m a i)
        else .overflow
      else weigh m a n (i+1) w := by
  have hb : balance m a i < 2^64 := SeenSize.u64At_lt ..
  rw [weigh,Uint64.addChecked,UInt64.toNat_ofNat_of_lt' hw,UInt64.toNat_ofNat_of_lt' hb]
  by_cases h : w + balance m a i < 2^64
  · simp only [ite_eq_left h,UInt64.toNat_add,UInt64.toNat_ofNat_of_lt' hw,
      UInt64.toNat_ofNat_of_lt' hb,Nat.mod_eq_of_lt h]
  · simp only [ite_eq_right h]

end Lantern.Reference.BoostApplies

import LanternReference.GetMatchingSourceAttestations
import LanternReference.GetBlockRootAtSlot

namespace Lantern.Reference.GetMatchingTargetAttestations

open Lantern.Models Lantern.Contract
open EthLib.Consensus (PendingAttestation getMatchingTargetAttestations)
export GetMatchingSourceAttestations (Args Part argsList shape Shape curRef curHead headAt part pos
  cursor cell need Recent current prev Entry Layout Readable StateAt before
  toEthLibPreset log2SlotsPerEpoch readCongr u64At_lt Write)
export GetBlockRootAtSlot (slotsPerHistoricalRoot)
export IsSlashableAttestationData (vectorBytesAt)

def bits : Shape → Nat
  | .mainnet => 13
  | .minimal => 6

def first (a : Args) := a.query.toNat <<< log2SlotsPerEpoch (shape a)
def hist (a : Args) := slotsPerHistoricalRoot (shape a)
def rootAt (a : Args) := a.state+184+32*(first a % hist a)
def targetAt (a : Args) (i : Nat) := cursor a i+120
def left (m : Memory) (a : Args) (i k : Nat) := u64At m (targetAt a i+k)
def right (m : Memory) (a : Args) (k : Nat) := u64At m (rootAt a+k)
def selected (m : Memory) (a : Args) (i : Nat) : Bool :=
  decide (left m a i 0 = right m a 0 ∧ left m a i 8 = right m a 8 ∧
    left m a i 16 = right m a 16 ∧ left m a i 24 = right m a 24)
def indices (m : Memory) (a : Args) (n : Nat) := (List.range n).filter (selected m a)
def used (m : Memory) (a : Args) (n : Nat) := (indices m a n).length
def item (a : Args) (i : Nat) := (part a).items[i]?.getD
  ⟨⟨#[],by simp⟩,⟨0,0,Vector.replicate 32 0,⟨0,Vector.replicate 32 0⟩,⟨0,Vector.replicate 32 0⟩⟩,0,0⟩

def Good (a : Args) := a.count = 0 ∨
  (first a < a.slot.toNat ∧ first a + hist a < 2^64)

def Writable (a : Args) (q : Address) :=
  (Recent a ∧ need a ≤ a.room ∧ Good a) ∧ Within (a.out+8) (16+8*a.count) q

def Roots (m : Memory) (a : Args) (st : StateAt a) :=
  ∀ j (h : j < (toEthLibPreset a.preset).SLOTS_PER_HISTORICAL_ROOT.toNat),
    st.blockRoots.elements[j] = vectorBytesAt m (a.state+184+32*j) 32

def Agreement (m : Memory) (a : Args) (status : Nat) :=
  ∀ st : StateAt a, st.slot = a.slot → Roots m a st →
    (st.currentEpochAttestations before).data = a.cur.items →
    (st.previousEpochAttestations before).data = a.old.items →
    let ref := getMatchingTargetAttestations st before a.query
    (status = 0 → ref = .ok (((indices m a a.count).map (item a)).toArray)) ∧
    (status = 2 → ∃ x y, ref = .error (.accessor (.slotOutOfRange x y))) ∧
    (status = 3 → ∃ x y, ref = .error (.accessor (.epochNotRecent a.query x y))) ∧
    (status = 4 → ref = .error (.accessor (.arith .overflow)))

def Stored (a : Args) (l : List Nat) (f : Memory) :=
  ∀ j (hj : j < l.length), HoldsU64 f (cell a j) (pos a l[j])

def result (m : Memory) (a : Args) (status : Nat) (f : Memory) : Prop :=
  Agreement m a status ∧
  ((status = 0 ∧ Recent a ∧ need a ≤ a.room ∧ Good a ∧ HoldsU64 f (a.out+8) 24 ∧
    HoldsU64 f (a.out+16) (used m a a.count) ∧ Stored a (indices m a a.count) f ∧
    ∀ q, ¬Within (a.out+8) (16+8*used m a a.count) q → f q = m q) ∨
   (status = 1 ∧ Recent a ∧ a.room < need a ∧ f = m) ∨
   (status = 3 ∧ ¬Recent a ∧ f = m) ∨
   (status = 2 ∧ Recent a ∧ need a ≤ a.room ∧ a.count ≠ 0 ∧ a.slot.toNat ≤ first a ∧ f = m) ∨
   (status = 4 ∧ Recent a ∧ need a ≤ a.room ∧ a.count ≠ 0 ∧ first a < a.slot.toNat ∧
     2^64 ≤ first a+hist a ∧ f = m))

def Post (m : Memory) (a : Args) (status : Nat) (f : Memory) :=
  result m a status f ∧ ∀ q, ¬Writable a q → f q = m q

def spec : Spec Args where
  name := "lantern_get_matching_target_attestations"
  entry := Entry
  readable := fun _ a => Readable a
  writable := fun _ a => Writable a
  state := fun _ _ _ => False
  resourceFootprint := fun _ _ _ => False
  result := result
  sufficient := fun _ a => need a ≤ a.room
  secret := fun _ _ _ => False
  callees := []
  effects := fun _ _ _ es => es = []
  stackBound
    | .x86_64, _, _ => 8
    | _, _, _ => 0

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a status f _ cap h
  change result m a status f at h
  rcases h.2 with ⟨rfl,_⟩ | ⟨_,_,bad,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩
  · decide
  · exact False.elim (Nat.not_lt_of_le cap bad)
  · decide
  · decide
  · decide

abbrev ControlTrace (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry m₁ a → Entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂

end Lantern.Reference.GetMatchingTargetAttestations

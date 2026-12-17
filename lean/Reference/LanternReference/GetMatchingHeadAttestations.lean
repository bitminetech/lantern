import LanternReference.GetMatchingTargetAttestations

namespace Lantern.Reference.GetMatchingHeadAttestations

open Lantern.Models Lantern.Contract
open EthLib.Consensus (PendingAttestation getMatchingHeadAttestations)
export GetMatchingSourceAttestations (Args Part argsList shape Shape curRef curHead headAt part pos
  cursor cell need Recent current prev Entry Layout Readable StateAt before
  toEthLibPreset log2SlotsPerEpoch readCongr u64At_lt Write)
export GetBlockRootAtSlot (slotsPerHistoricalRoot)
export IsSlashableAttestationData (vectorBytesAt)
export GetMatchingTargetAttestations (bits first hist rootAt targetAt left right item Good Writable Roots Stored)

def targetMatch := GetMatchingTargetAttestations.selected
def slot (m : Memory) (a : Args) (i : Nat) := u64At m (cursor a i+24)
def blockAt (m : Memory) (a : Args) (i : Nat) := a.state+184+32*(slot m a i % hist a)
def beacon (m : Memory) (a : Args) (i k : Nat) := u64At m (cursor a i+40+k)
def blockWord (m : Memory) (a : Args) (i k : Nat) := u64At m (blockAt m a i+k)
def headMatch (m : Memory) (a : Args) (i : Nat) : Bool :=
  decide (beacon m a i 0 = blockWord m a i 0 ∧ beacon m a i 8 = blockWord m a i 8 ∧
    beacon m a i 16 = blockWord m a i 16 ∧ beacon m a i 24 = blockWord m a i 24)
def selected (m : Memory) (a : Args) (i : Nat) := targetMatch m a i && headMatch m a i
def available (m : Memory) (a : Args) (i : Nat) :=
  slot m a i < a.slot.toNat ∧ slot m a i+hist a < 2^64 ∧ a.slot.toNat ≤ slot m a i+hist a
def indices (m : Memory) (a : Args) (n : Nat) := (List.range n).filter (selected m a)
def used (m : Memory) (a : Args) (n : Nat) := (indices m a n).length

def Agreement (m : Memory) (a : Args) (status : Nat) :=
  ∀ st : StateAt a, st.slot = a.slot → Roots m a st →
    (st.currentEpochAttestations before).data = a.cur.items →
    (st.previousEpochAttestations before).data = a.old.items →
    let ref := getMatchingHeadAttestations st before a.query
    (status = 0 → ref = .ok (((indices m a a.count).map (item a)).toArray)) ∧
    (status = 2 → ∃ x y, ref = .error (.accessor (.slotOutOfRange x y))) ∧
    (status = 3 → ∃ x y, ref = .error (.accessor (.epochNotRecent a.query x y))) ∧
    (status = 4 → ref = .error (.accessor (.arith .overflow)))

def result (m : Memory) (a : Args) (status : Nat) (f : Memory) : Prop :=
  Agreement m a status ∧
  ((status = 0 ∧ Recent a ∧ need a ≤ a.room ∧ Good a ∧ HoldsU64 f (a.out+8) 24 ∧
    HoldsU64 f (a.out+16) (used m a a.count) ∧ Stored a (indices m a a.count) f ∧
    ∀ q, ¬Within (a.out+8) (16+8*used m a a.count) q → f q = m q) ∨
   (status = 1 ∧ Recent a ∧ a.room < need a ∧ f = m) ∨
   (status = 3 ∧ ¬Recent a ∧ f = m) ∨
   (status = 2 ∧ Recent a ∧ need a ≤ a.room ∧ a.count ≠ 0 ∧ a.slot.toNat ≤ first a ∧ f = m) ∨
   (status = 4 ∧ Recent a ∧ need a ≤ a.room ∧ a.count ≠ 0 ∧ first a < a.slot.toNat ∧
     2^64 ≤ first a+hist a ∧ f = m) ∨
   ((status = 2 ∨ status = 4) ∧ Recent a ∧ need a ≤ a.room ∧ Good a ∧
     ∃ i, i < a.count ∧ targetMatch m a i = true ∧
       (∀ j, j < i → targetMatch m a j = true → available m a j) ∧
       ((status = 2 ∧ (a.slot.toNat ≤ slot m a i ∨
          (slot m a i+hist a < 2^64 ∧ slot m a i+hist a < a.slot.toNat))) ∨
        (status = 4 ∧ slot m a i < a.slot.toNat ∧ 2^64 ≤ slot m a i+hist a)) ∧
       ∀ q, ¬Within (a.out+24) (8*used m a i) q → f q = m q))

def Post (m : Memory) (a : Args) (status : Nat) (f : Memory) :=
  result m a status f ∧ ∀ q, ¬Writable a q → f q = m q

def spec : Spec Args where
  name := "lantern_get_matching_head_attestations"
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
  rcases h.2 with ⟨rfl,_⟩ | ⟨_,_,bad,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨(rfl|rfl),_⟩
  · decide
  · exact False.elim (Nat.not_lt_of_le cap bad)
  · decide
  · decide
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

end Lantern.Reference.GetMatchingHeadAttestations

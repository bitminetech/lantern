import EthLib.Consensus.Transition.EpochJustification
import LanternReference.AppendPendingDeposit
import LanternReference.EpochReset
import LanternReference.IsSlashableAttestationData

namespace Lantern.Reference.GetMatchingSourceAttestations

open Lantern.Models Lantern.Contract
open EthLib.Consensus (BeaconState PendingAttestation getMatchingSourceAttestations)
export EpochReset (Write)
export GetCurrentEpoch (u64At_lt)
export AppendPendingDeposit (readCongr)
export NodeBuilders (toEthLibPreset fixedBytes)
export ComputeEpochAtSlot (log2SlotsPerEpoch)


structure Part (p : Preset) where
  items : Array (PendingAttestation (toEthLibPreset p))
  off : Nat → Nat

structure Args where
  preset : Preset
  state : Nat
  epoch : Nat
  out : Nat
  extent : Nat
  room : Nat
  slot : UInt64
  query : UInt64
  cur : Part preset
  old : Part preset

def argsList (a : Args) := [a.state,a.epoch,a.out]
abbrev Shape := Preset
def shape (a : Args) := a.preset
def curRef : Shape → Nat
  | .mainnet => 0x290158
  | .minimal => 0x1b58

def curHead (a : Args) := a.state+curRef (shape a)
def current (a : Args) := a.slot.toNat >>> log2SlotsPerEpoch (shape a)
def prev (a : Args) := current a - 1
def Recent (a : Args) := a.query.toNat = prev a ∨ a.query.toNat = current a
def headAt (a : Args) := if a.query.toNat = current a then curHead a else curHead a-16
def part (a : Args) := if a.query.toNat = current a then a.cur else a.old
def Args.count (a : Args) := (part a).items.size
def pos (a : Args) := (part a).off
def cursor (a : Args) (i : Nat) := a.state+pos a i
def cell (a : Args) (i : Nat) := a.out+24+8*i
def need (a : Args) := 24+8*a.count

/-- Each output denotes a whole input record including its packed committee bits. -/
def RecordAt (m : Memory) (q len : Nat) {p : EthLib.Consensus.Preset}
    (r : PendingAttestation p) : Prop :=
  let off := u64At m (q+8)
  let bits := r.aggregationBits.bits
  u64At m (q+16) = bits.size ∧
  (∀ j (hj : j < bits.size), 168 ≤ off ∧ off+j/8 < len ∧
    (u8At m (q+off+j/8)).testBit (j%8) = bits[j]) ∧
  IsSlashableAttestationData.attestationDataAt m (q+24) = r.data ∧
  u64At m (q+152) = r.inclusionDelay.toNat ∧ u64At m (q+160) = r.proposerIndex.toNat

structure Layout (m : Memory) (a : Args) (h : Nat) (b : Part a.preset) : Prop where
  offsetEq : u64At m h = b.off 0
  countEq : u64At m (h+8) = b.items.size
  limit : b.items.size ≤ (toEthLibPreset a.preset).MAX_ATTESTATIONS.toNat *
    (toEthLibPreset a.preset).SLOTS_PER_EPOCH.toNat
  records : ∀ i (hi : i < b.items.size),
    let q := a.state+b.off i
    let len := u64At m q
    fixedBytes a.preset .phase0 ≤ b.off i ∧ b.off i % 8 = 0 ∧ 168 ≤ len ∧
    b.off (i+1) = b.off i+len ∧ b.off (i+1) ≤ a.extent ∧ RecordAt m q len b.items[i]

structure Entry (m : Memory) (a : Args) : Prop where
  stateFit : Fits a.state a.extent
  queryFit : Fits a.epoch 8
  outFit : Fits a.out a.room
  stateAligned : a.state % 8 = 0
  epochAligned : a.epoch % 8 = 0
  outAligned : a.out % 8 = 0
  apart : Apart a.state a.extent a.out a.room
  separate : Apart a.epoch 8 a.out a.room
  header : 8 ≤ a.room
  fixed : fixedBytes a.preset .phase0 ≤ a.extent
  extentEq : u64At m a.state = a.extent
  sizeEq : u64At m a.out = a.room
  slotEq : u64At m (a.state+48) = a.slot.toNat
  epochEq : u64At m a.epoch = a.query.toNat
  curLayout : Layout m a (curHead a) a.cur
  oldLayout : Layout m a (curHead a-16) a.old

def Readable (a : Args) (q : Address) :=
  Within a.state a.extent q ∨ Within a.epoch 8 q ∨ Within a.out 8 q
def Writable (a : Args) (q : Address) :=
  (Recent a ∧ need a ≤ a.room) ∧ Within (a.out+8) (16+8*a.count) q

abbrev StateAt (a : Args) := BeaconState (toEthLibPreset a.preset) .phase0
theorem before : EthLib.Base.Fork.phase0 < .altair := by decide

def Agreement (a : Args) :=
  ∀ st : StateAt a, st.slot = a.slot →
    (st.currentEpochAttestations before).data = a.cur.items →
    (st.previousEpochAttestations before).data = a.old.items →
    getMatchingSourceAttestations st before a.query =
      if a.query.toNat = prev a ∨ a.query.toNat = current a then .ok (part a).items
      else .error (.accessor (.epochNotRecent a.query (EthLib.Consensus.getPreviousEpoch st)
        (EthLib.Consensus.getCurrentEpoch st)))

def Stored (a : Args) (n : Nat) (f : Memory) :=
  ∀ j, j < n → HoldsU64 f (cell a j) (pos a j)

def result (m : Memory) (a : Args) (status : Nat) (f : Memory) : Prop :=
  Agreement a ∧
  ((status = 0 ∧ Recent a ∧ need a ≤ a.room ∧ HoldsU64 f (a.out+8) 24 ∧
    HoldsU64 f (a.out+16) a.count ∧ Stored a a.count f) ∨
   (status = 1 ∧ Recent a ∧ a.room < need a ∧ f = m) ∨
   (status = 3 ∧ ¬Recent a ∧ f = m))

def Post (m : Memory) (a : Args) (status : Nat) (f : Memory) :=
  result m a status f ∧ ∀ q, ¬Writable a q → f q = m q

def spec : Spec Args where
  name := "lantern_get_matching_source_attestations"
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
  rcases h.2 with ⟨rfl,_⟩ | ⟨_,_,bad,_⟩ | ⟨rfl,_⟩
  · decide
  · exact False.elim (Nat.not_lt_of_le cap bad)
  · decide

abbrev ControlTrace (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry m₁ a → Entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂

end Lantern.Reference.GetMatchingSourceAttestations

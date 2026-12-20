import LanternReference.GetActiveValidatorIndices
import LanternReference.GetSeed
import LanternReference.CommitteeKey
import LanternReference.CommitteeFind

namespace Lantern.Reference.GetCommitteeCountPerSlot

open Lantern.Contract Lantern.Models
set_option maxHeartbeats 1200000
open GetActiveValidatorIndices (toEthLibPreset validatorsCountAt validatorsPartOffsetAt)

def divisorShift : Preset → Nat
  | .mainnet => 12
  | .minimal => 5

def maximum : Preset → Nat
  | .mainnet => 64
  | .minimal => 4

def countOf (p : Preset) (n : Nat) := max 1 (min (maximum p) (n / 2^divisorShift p))

def count (p : Preset) (m : Memory) (s ep : Nat) :=
  EthLib.Consensus.getCommitteeCountPerSlot
    (GetActiveValidatorIndices.stateAt p m s) (IsActiveValidator.epochAt m ep)


structure Args where
  preset : Preset
  state : Nat
  epoch : Nat
  cache : Nat
  scratch : Nat
  out : Nat
  extent : Nat
  room : Nat
  cacheBytes : Nat
  capacity : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.state,a.epoch,a.cache,a.scratch,a.out]

def stride (a : Args) := 128+24+8*a.capacity
def row (a : Args) (i : Nat) := a.cache+24+i*stride a
def cachedIndices (m : Memory) (a : Args) (i : Nat) :=
  (List.range (u64At m (row a i+16))).map fun j =>
    UInt64.ofNat (u64At m (row a i+152+8*j))

def seed (m : Memory) (a : Args) :=
  EthLib.Consensus.getSeed (GetRandaoMix.stateAt a.preset m a.state)
    (UInt64.ofNat (u64At m a.epoch)) EthLib.Consensus.DOMAIN_BEACON_ATTESTER

def lookupKey (m : Memory) (a : Args) : CommitteeKey.Args :=
  ⟨a.preset,a.state,a.epoch,0,u64At m a.epoch,u64At m (a.state+48)⟩

def keyMatches (m : Memory) (a : Args) (i : Nat) :=
  u64At m (row a i) = 1 ∧ u64At m (row a i+8) = u64At m a.epoch ∧
  (∃ key, seed m a = .ok key ∧ HoldsBytes m (row a i+24) ⟨key.toArray⟩) ∧
  ∀ j, j < 8 → u64At m (row a i+56+8*j) = CommitteeKey.word m (lookupKey m a) j

/-- The owner of a cache keeps shufflings for the same chain. An entry with
the requested key is a permutation of the active registry indices. -/
structure Cache (m : Memory) (a : Args) : Prop where
  size : u64At m a.cache = a.cacheBytes
  aligned : a.cache % 8 = 0
  extent : Fits a.cache a.cacheBytes
  room : 24+4*stride a ≤ a.cacheBytes
  cap : u64At m (a.cache+8) = a.capacity
  sound : ∀ i, i < 4 → keyMatches m a i →
    u64At m (row a i+16) ≤ a.capacity ∧
    (cachedIndices m a i).Perm (GetActiveValidatorIndices.ref a.preset m a.state a.epoch)

def required (m : Memory) (a : Args) := 1048576+24+validatorsCountAt a.preset m a.state*8

def Readable (a : Args) (q : Address) :=
  Within a.state a.extent q ∨ Within a.epoch 8 q ∨ Within a.scratch 8 q ∨
    Within a.cache a.cacheBytes q

structure Entry (m : Memory) (a : Args) : Prop where
  stateFit : Fits a.state a.extent
  stateAligned : a.state % 8 = 0
  stateSize : u64At m a.state = a.extent
  minimum : GetActiveValidatorIndices.beaconStateMinBytes a.preset ≤
    validatorsPartOffsetAt a.preset m a.state
  aligned : validatorsPartOffsetAt a.preset m a.state % 8 = 0
  extent : validatorsPartOffsetAt a.preset m a.state +
    128*validatorsCountAt a.preset m a.state ≤ a.extent
  epochFit : Fits a.epoch 8
  epochAligned : a.epoch % 8 = 0
  scratchFit : Fits a.scratch a.room
  scratchAligned : a.scratch % 8 = 0
  header : 8 ≤ a.room
  size : u64At m a.scratch = a.room
  outputFit : Fits a.out 8
  outputAligned : a.out % 8 = 0
  cache : if a.cache = 0 then a.cacheBytes = 0 else Cache m a
  apartS : Apart a.scratch a.room a.state a.extent
  apartE : Apart a.scratch a.room a.epoch 8
  apartC : Apart a.scratch a.room a.cache a.cacheBytes
  outS : Apart a.out 8 a.state a.extent
  outE : Apart a.out 8 a.epoch 8
  outC : Apart a.out 8 a.cache a.cacheBytes
  outScratch : Apart a.out 8 a.scratch a.room
  cacheS : Apart a.cache a.cacheBytes a.state a.extent
  cacheE : Apart a.cache a.cacheBytes a.epoch 8

def result (m : Memory) (a : Args) (status : Nat) (b : Memory) : Prop :=
  if required m a ≤ a.room then
    status = Status.OK ∧ HoldsU64 b a.out (count a.preset m a.state a.epoch).toNat
  else status = Status.BUFFER_TOO_SMALL ∧ SameBytes m b a.out 8

def spec : Spec Args where
  name := "lantern_get_committee_count_per_slot"
  entry := Entry
  readable := fun _ a => Readable a
  writable := fun _ a => Within a.out 8
  state := fun _ a => Within a.cache a.cacheBytes
  resourceFootprint := fun _ _ _ => False
  result := result
  sufficient := fun m a => required m a ≤ a.room
  secret := fun _ _ _ => False
  callees := ["lantern_get_seed","lantern_get_randao_mix","lantern_sha256_short",
    "crypto_sha256","lantern_committee_key","lantern_committee_find"]
  effects := fun _ _ _ es => es = []
  stackBound := fun isa _ _ => 336 + GetSeed.stackBytes isa

attribute [local irreducible] required count seed result

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a st b _ hs res
  dsimp only [spec] at hs res
  unfold result at res
  split at res
  · exact fun h => (by decide : Status.OK ≠ Status.BUFFER_TOO_SMALL) (res.1.symm.trans h)
  · contradiction

abbrev ControlTrace (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry m₁ a → Entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂

end Lantern.Reference.GetCommitteeCountPerSlot

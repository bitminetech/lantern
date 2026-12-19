import LanternReference.GetPtc
import LanternReference.SortU64

namespace Lantern.Reference.GetIndexedPayloadAttestation

open Lantern.Models Lantern.Contract
open EthLib.Consensus (PayloadAttestation getIndexedPayloadAttestation)
open GetPtc (toEthLibPreset slotsPerEpoch count extent width)

structure Args where
  preset : Preset
  state : Nat
  vote : Nat
  config : Nat
  out : Nat
  capacity : Nat
  current : Nat
  requested : Nat
  forkEpoch : Nat
  masks : Nat → Nat
  members : Nat → UInt64
  payload : Nat → Nat

def argsList (a : Args) := [a.state,a.vote,a.config,a.out]
def groups : Preset → Nat
  | .mainnet => 8
  | .minimal => 1
def bits : Preset → Nat
  | .mainnet => 64
  | .minimal => 16
def need (a : Args) := 168 + width a.preset
def sufficient (a : Args) := need a ≤ a.capacity
instance (a : Args) : Decidable (sufficient a) := by unfold sufficient;infer_instance
def maskAddr (a : Args) (j : Nat) := a.vote + 8*j
def body (a : Args) := maskAddr a (groups a.preset)
def payloadAddr (a : Args) (i : Nat) := body a + 8*i
def dest (a : Args) (i : Nat) := a.out + 24 + 8*i
def cell (a : Args) (i : Nat) := a.out + 168 + 8*i
def query (a : Args) : GetPtc.Args := ⟨a.preset,a.state,body a+32,a.config,a.out⟩
def epoch (a : Args) := a.requested / slotsPerEpoch a.preset
def nowEpoch (a : Args) := a.current / slotsPerEpoch a.preset
def available (a : Args) :=
  a.forkEpoch ≤ epoch a ∧ nowEpoch a ≤ epoch a + 1 ∧ epoch a ≤ nowEpoch a + 1
instance (a : Args) : Decidable (available a) := by unfold available;infer_instance
def index (a : Args) := a.requested + slotsPerEpoch a.preset - nowEpoch a * slotsPerEpoch a.preset
def seat (a : Args) (i : Nat) := GetPtc.row (query a) (index a) + 8*i
def mask (a : Args) (j k : Nat) := a.masks j >>> k
def chosen (a : Args) (i : Nat) :=
  decide (mask a (i / bits a.preset) (i % bits a.preset) % 2 = 1)
def selected (a : Args) (i : Nat) :=
  (List.range i).filterMap fun j => if chosen a j then some (a.members j) else none
def signers (a : Args) := selected a (count a.preset)
def sortArgs (a : Args) : SortU64.Args := ⟨a.out+168,a.out+16,signers a⟩

structure Entry (m : Memory) (a : Args) : Prop where
  stateFit : Fits a.state (extent a.preset)
  voteFit : Fits a.vote (8*groups a.preset+144)
  configFit : Fits a.config 1928
  outFit : Fits a.out a.capacity
  stateAligned : a.state%8 = 0
  voteAligned : a.vote%8 = 0
  configAligned : a.config%8 = 0
  outAligned : a.out%8 = 0
  stateOut : Apart a.state (extent a.preset) a.out a.capacity
  voteOut : Apart a.vote (8*groups a.preset+144) a.out a.capacity
  configOut : Apart a.config 1928 a.out a.capacity
  header : 8 ≤ a.capacity
  size : u64At m a.out = a.capacity
  current : u64At m (a.state+48) = a.current
  requested : u64At m (body a+32) = a.requested
  forkEpoch : u64At m (a.config+112) = a.forkEpoch
  masks : ∀ j, j < groups a.preset → u64At m (maskAddr a j) = a.masks j
  members : available a → ∀ i, i < count a.preset → u64At m (seat a i) = (a.members i).toNat
  payload : ∀ i, i < 18 → u64At m (payloadAddr a i) = a.payload i

def attestation (m : Memory) (a : Args) : PayloadAttestation (toEthLibPreset a.preset) :=
  ⟨⟨Vector.ofFn fun i => chosen a i.val⟩,
    ⟨Vector.ofFn fun i => UInt8.ofNat (u8At m (body a+i.val)), UInt64.ofNat a.requested,
      decide (u8At m (body a+40) ≠ 0),decide (u8At m (body a+41) ≠ 0)⟩,
    Vector.ofFn fun i => UInt8.ofNat (u8At m (body a+48+i.val))⟩

def Agreement (m : Memory) (a : Args) :=
  ∀ cfg st, GetPtc.Represents m (query a) cfg st →
    match getIndexedPayloadAttestation cfg st (by decide) (attestation m a) with
    | .error _ => ¬available a
    | .ok v => available a ∧ v.attestingIndices.data.toList = SortU64.sort (signers a) ∧
      v.data = (attestation m a).data ∧ v.signature = (attestation m a).signature

def Writable (a : Args) (p : Address) :=
  sufficient a ∧ available a ∧ Within (a.out+8) (160+8*(signers a).length) p

/-- The terminal sort reads only the count and the entries published by this invocation. -/
def Readable (a : Args) (p : Address) :=
  Within a.state (extent a.preset) p ∨ Within a.vote (8*groups a.preset+144) p ∨
  Within a.config 1928 p ∨ Within a.out 8 p ∨ Writable a p

def Result (m : Memory) (a : Args) (st : Nat) (b : Memory) :=
  if sufficient a then Agreement m a ∧
    if available a then st = 0 ∧ HoldsU64 b (a.out+8) 168 ∧
      HoldsU64 b (a.out+16) (signers a).length ∧
      (∀ i, i < 18 → u64At b (dest a i) = a.payload i) ∧
      SortU64.Stored b (sortArgs a) (SortU64.sort (signers a))
    else st = 71 ∧ b = m
  else st = 1 ∧ b = m

def spec : Spec Args where
  name := "lantern_get_indexed_payload_attestation"
  entry := Entry
  readable := fun _ a => Readable a
  writable := fun _ a => Writable a
  state := fun _ _ _ => False
  resourceFootprint := fun _ _ _ => False
  result := Result
  sufficient := fun _ a => sufficient a
  secret := fun _ _ _ => False
  callees := ["lantern_sort_u64"]
  effects := fun _ _ _ es => es = []
  stackBound
    | .x86_64, _, _ => 8
    | _, _, _ => 0

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a st b _ h res
  change sufficient a at h
  change Result m a st b at res
  rw [Result,ite_eq_left h] at res
  have tail := res.2
  split at tail <;> rw [tail.1] <;> decide

end Lantern.Reference.GetIndexedPayloadAttestation

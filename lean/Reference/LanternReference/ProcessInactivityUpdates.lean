import LanternReference.GetEligibleValidatorIndices
import EthLib.Consensus.Transition.EpochParticipation

namespace Lantern.Reference.ProcessInactivityUpdates

open Lantern.Models Lantern.Contract
open EthLib.Consensus (Validator BeaconState Config processInactivityUpdates InactivityScores)
open GetEligibleValidatorIndices (toEthLibPreset log2SlotsPerEpoch)

structure Args where
  preset : Preset
  fork : Fork
  altair : .altair ≤ forkToEthLib fork
  state : Nat
  config : Nat
  scratch : Nat
  out : Nat
  extent : Nat
  capacity : Nat
  offset : Nat
  prev : Nat
  start : Nat
  slot : UInt64
  finalized : UInt64
  bias : UInt64
  rate : UInt64
  items : Array Validator
  flags : Nat → UInt8
  scores : Nat → UInt64

def argsList (a : Args) := [a.state,a.config,a.scratch,a.out]

def registry (a : Args) : GetEligibleValidatorIndices.Args :=
  ⟨a.preset,a.fork,a.state,a.scratch,a.extent,a.capacity,a.offset,a.slot,a.items⟩

def Args.validators (a : Args) := a.items.size
def validatorsOffset (p : Preset) := GetEligibleValidatorIndices.valRef p
def flagsOffset (p : Preset) := if p = .mainnet then 0x290148 else 0x1b48
def field (a : Args) := a.state + validatorsOffset a.preset
def flagsField (a : Args) := a.state + flagsOffset a.preset
def source (a : Args) (i : Nat) := a.state + a.offset + 128*i
def atFlag (a : Args) (i : Nat) := a.state + a.prev + i
def dest (a : Args) (i : Nat) := a.state + a.start + 8*i
def need (a : Args) := 1048576 + 3*(24+8*a.validators)
def current (a : Args) := GetEligibleValidatorIndices.current (registry a)
def previous (a : Args) := current a - 1
def activation (a : Args) := GetEligibleValidatorIndices.act (registry a)
def exitAt (a : Args) := GetEligibleValidatorIndices.leaveEpoch (registry a)
def slashed (a : Args) := GetEligibleValidatorIndices.slashed (registry a)
def withdraw (a : Args) := GetEligibleValidatorIndices.withdraw (registry a)
def active (a : Args) (i : Nat) := decide (activation a i < current a) && decide (current a ≤ exitAt a i)
def eligible (a : Args) (i : Nat) := active a i || (slashed a i && decide (current a < withdraw a i))
def hit (a : Args) (i : Nat) := active a i && (EthLib.Consensus.hasFlag (a.flags i) 1 && !slashed a i)
def biasPtr (a : Args) := if a.finalized.toNat < current a then a.config+192 else 0
def recovery (a : Args) :=
  if a.finalized.toNat < current a ∧ current a ≤ a.finalized.toNat + 5 then a.rate.toNat else 0
def scored (a : Args) (i : Nat) :=
  if hit a i then (a.scores i).toNat - 1 else (a.scores i).toNat + a.bias.toNat
def bad (a : Args) (i : Nat) : Prop :=
  eligible a i = true ∧ (current a ≤ a.finalized.toNat ∨ 2^64 ≤ scored a i)
instance (a : Args) (i : Nat) : Decidable (bad a i) := by unfold bad;infer_instance
def updated (a : Args) (i : Nat) :=
  if current a = 0 ∨ eligible a i = false then (a.scores i).toNat else scored a i - recovery a
def valid (a : Args) (n : Nat) := ∀ i, i < n → ¬bad a i

def Readable (a : Args) (q : Address) :=
  Within a.state a.extent q ∨ Within (a.config+192) 16 q ∨ Within a.scratch 8 q
def Writable (a : Args) (q : Address) :=
  Within a.out 8 q ∨ Within (dest a 0) (8*a.validators) q

structure Entry (m : Memory) (a : Args) : Prop where
  validators : GetEligibleValidatorIndices.Entry m (registry a)
  configFit : Fits a.config 1928
  configAligned : a.config%8 = 0
  outFit : Fits a.out 8
  outAligned : a.out%8 = 0
  workConfig : Apart a.scratch a.capacity a.config 1928
  workOut : Apart a.scratch a.capacity a.out 8
  stateOut : Apart a.state a.extent a.out 8
  stateConfig : Apart a.state a.extent a.config 1928
  outConfig : Apart a.out 8 a.config 1928
  bias : u64At m (a.config+192) = a.bias.toNat
  rate : u64At m (a.config+200) = a.rate.toNat
  final : u64At m (flagsField a+120) = a.finalized.toNat
  prevRef : u64At m (flagsField a) = a.prev
  flagCount : u64At m (flagsField a+8) = a.validators
  scoresRef : u64At m (flagsField a+160) = a.start
  scoreCount : u64At m (flagsField a+168) = a.validators
  flagAligned : a.prev%8 = 0
  scoreAligned : a.start%8 = 0
  afterRows : a.offset+128*a.validators ≤ a.prev
  afterFlags : a.prev+a.validators ≤ a.start
  fits : a.start+8*a.validators ≤ a.extent
  flags : ∀ i, i < a.validators → byteAt m (atFlag a i) = a.flags i
  scores : ∀ i, i < a.validators → u64At m (dest a i) = (a.scores i).toNat

abbrev Pre (a : Args) := GetEligibleValidatorIndices.StateAt (registry a)
abbrev Scores (a : Args) := InactivityScores (toEthLibPreset a.preset) (forkToEthLib a.fork)

structure Matches (a : Args) (cfg : Config) (s : Pre a) : Prop where
  slot : s.slot = a.slot
  items : s.validators.data = a.items
  finalized : s.finalizedCheckpoint.epoch = a.finalized
  flags : ∀ i, i < a.validators → (s.previousEpochParticipation a.altair).data[i]? = some (a.flags i)
  size : (s.inactivityScores a.altair).data.size = a.validators
  scores : ∀ i, i < a.validators → (s.inactivityScores a.altair).data[i]? = some (a.scores i)
  bias : cfg.INACTIVITY_SCORE_BIAS = a.bias
  rate : cfg.INACTIVITY_SCORE_RECOVERY_RATE = a.rate

def Stored (a : Args) (n : Nat) (b : Memory) :=
  ∀ i, i < a.validators → HoldsU64 b (dest a i) (if i < n then updated a i else (a.scores i).toNat)

def Success (a : Args) (b : Memory) :=
  HoldsU64 b a.out 0 ∧ Stored a a.validators b ∧
  ∀ cfg s, Matches a cfg s → ∃ xs : Scores a,
    processInactivityUpdates cfg s a.altair = .ok { s with inactivityScores := fun _ => xs } ∧
    xs.data.size = a.validators ∧ ∀ i, i < a.validators →
      xs.data[i]? = some (UInt64.ofNat (u64At b (dest a i)))

def Rejected (a : Args) (b : Memory) :=
  HoldsU64 b a.out 4 ∧ (∃ i, i < a.validators ∧ valid a i ∧ bad a i ∧ Stored a i b) ∧
  ∀ cfg s, Matches a cfg s → ∃ err, processInactivityUpdates cfg s a.altair = .error (.accessor (.arith err))

def Result (m : Memory) (a : Args) (st : Nat) (b : Memory) :=
  if need a ≤ a.capacity then st = 0 ∧ (Success a b ∨ Rejected a b)
  else st = 1 ∧ b = m

def spec : Spec Args where
  name := "lantern_process_inactivity_updates"
  entry := Entry
  readable := fun _ a => Readable a
  writable := fun _ a => Writable a
  state := fun _ a => Within a.state a.extent
  resourceFootprint := fun _ _ _ => False
  result := Result
  sufficient := fun _ a => need a ≤ a.capacity
  secret := fun _ _ _ => False
  callees := []
  effects := fun _ _ _ es => es = []
  stackBound
    | .x86_64, _, _ => 8
    | _, _, _ => 0

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a st b _ enough h
  change need a ≤ a.capacity at enough
  change Result m a st b at h
  rw [Result,ite_eq_left enough] at h
  rw [h.1]
  decide

end Lantern.Reference.ProcessInactivityUpdates

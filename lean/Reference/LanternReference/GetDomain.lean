import LanternReference.ComputeDomain
import LanternReference.GetCurrentEpoch

namespace Lantern.Reference.GetDomain

open Lantern.Contract EthLib.Consensus

structure Args where
  state : Nat
  kind : Nat
  epoch : Nat
  work : Nat
  out : Nat
  stateBytes : Nat
  capacity : Nat
  deriving Repr, DecidableEq

def argsList (a : Args) := [a.state, a.kind, a.epoch, a.work, a.out]

abbrev required := ComputeDomain.required

structure Entry (m : Memory) (a : Args) : Prop where
  stateFit : Fits a.state a.stateBytes
  minSize : 72 ≤ a.stateBytes
  stateAlign : a.state % 8 = 0
  epochFit : Fits a.epoch 8
  epochAlign : a.epoch % 8 = 0
  kindFit : Fits a.kind 4
  kindAlign : a.kind % 4 = 0
  workFit : Fits a.work a.capacity
  outFit : Fits a.out 32
  workAlign : a.work % 8 = 0
  outAlign : a.out % 4 = 0
  workState : Apart a.work a.capacity a.state a.stateBytes
  outState : Apart a.out 32 a.state a.stateBytes
  workEpoch : Apart a.work a.capacity a.epoch 8
  outEpoch : Apart a.out 32 a.epoch 8
  workKind : Apart a.work a.capacity a.kind 4
  outKind : Apart a.out 32 a.kind 4
  workOut : Apart a.work a.capacity a.out 32
  header : 8 ≤ a.capacity
  count : u64At m a.work = a.capacity

def Readable (a : Args) (p : Address) :=
  Within a.state a.stateBytes p ∨ Within a.epoch 8 p ∨ Within a.kind 4 p ∨ Within a.work a.capacity p

def Writable (a : Args) (p : Address) :=
  (Within a.work a.capacity p ∧ a.work+8 ≤ p.toNat) ∨ Within a.out 32 p

def selected (m : Memory) (a : Args) :=
  if u64At m a.epoch < u64At m (a.state+64) then a.state+56 else a.state+60

def child (m : Memory) (a : Args) : ComputeDomain.Args :=
  ⟨a.kind, selected m a, a.state+16, a.work, a.out, a.capacity⟩

def versions (m : Memory) (a : Args) : ForkVersions :=
  ⟨Vector.ofFn fun i => byteAt m (a.state+56+i.val),
   Vector.ofFn fun i => byteAt m (a.state+60+i.val),
   UInt64.ofNat (u64At m (a.state+64))⟩

/-- These are all the fields read by ETHLIB with the explicit epoch required
by the ABI. Quantify over every preset, fork and completion of the state. -/
def matchesState {p f} (m : Memory) (a : Args) (s : BeaconState p f) :=
  s.forkVersions = versions m a ∧ s.genesisValidatorsRoot = E1Hash2.rootAt m (a.state+16)

theorem inhabitedState (m : Memory) (a : Args) (p : Lantern.Models.Preset) :
    ∃ s : BeaconState (ComputeEpochAtSlot.toEthLibPreset p) .phase0, matchesState m a s :=
  ⟨{ GetCurrentEpoch.stateAt p m a.state with
      forkVersions := versions m a
      genesisValidatorsRoot := E1Hash2.rootAt m (a.state+16) },rfl,rfl⟩

def result (m : Memory) (a : Args) (status : Nat) (after : Memory) : Prop :=
  if required ≤ a.capacity then
    status = Status.OK ∧ ∃ d, (∀ (cfg : Config) {p f} (s : BeaconState p f), matchesState m a s →
      getDomain cfg s (GetSeed.domainTypeAt m a.kind) (some (UInt64.ofNat (u64At m a.epoch))) = .ok d) ∧
      HoldsBytes after a.out ⟨d.toArray⟩
  else status = Status.BUFFER_TOO_SMALL ∧
    ∀ q, Within a.out 32 q ∨ Within a.work a.capacity q → after q = m q

def spec : Spec Args where
  name := "lantern_get_domain"
  entry := Entry
  readable _ := Readable
  writable _ := Writable
  state _ _ _ := False
  result := result
  sufficient _ a := required ≤ a.capacity
  secret _ a p := ¬(Within a.epoch 8 p ∨ Within (a.state+64) 8 p ∨ Within a.work 8 p)
  callees := ["lantern_compute_domain", "lantern_compute_fork_data_root", "lantern_sr_hash", "crypto_sha256"]
  stackBound isa _ _ := match isa with
    | .x86_64 => 592
    | .arm64 => 496
    | .riscv64 => 560

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a s f _ h hs
  change result m a s f at hs
  change required ≤ a.capacity at h
  rw [result, ite_eq_left h] at hs
  rw [hs.1]
  decide

end Lantern.Reference.GetDomain

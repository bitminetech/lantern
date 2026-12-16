import EthLib.Consensus.Transition.EpochParticipation
import LanternReference.EpochReset
import LanternReference.IsActiveValidator
import LanternReference.AllZero
import LanternReference.DecreaseBalance

namespace Lantern.Reference.ParticipationFlagUpdates

open Lantern.Models Lantern.Contract
open EthLib.Consensus (BeaconState processParticipationFlagUpdates)
export ComputeEpochAtSlot (toEthLibPreset)
export EpochReset (Write)
export GetCurrentEpoch (u64At_lt)

abbrev Args := EpochReset.Args
abbrev argsList := EpochReset.argsList
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000

def head : Preset → Nat
  | .mainnet => 0x290148
  | .minimal => 0x1b48

def validators : Preset → Nat
  | .mainnet => 0x80130
  | .minimal => 0x1130

def prevOff (m : Memory) (a : Args) := u64At m (a.state + head a.preset)
def currOff (m : Memory) (a : Args) := u64At m (a.state + head a.preset + 16)
def nextOff (m : Memory) (a : Args) := u64At m (a.state + head a.preset + 160)
def flags (m : Memory) (a : Args) := u64At m (a.state + head a.preset + 24)
def size (m : Memory) (a : Args) := u64At m (a.state + validators a.preset)
def prev (m : Memory) (a : Args) := a.state + prevOff m a
def curr (m : Memory) (a : Args) := a.state + currOff m a
def prevCount (a : Args) := a.state + head a.preset + 8
def currCount (a : Args) := a.state + head a.preset + 24

structure Entry (m : Memory) (a : Args) : Prop extends EpochReset.Entry m a where
  fixed : head a.preset + 168 ≤ prevOff m a
  prevAligned : prevOff m a % 8 = 0
  currAligned : currOff m a % 8 = 0
  nextAligned : nextOff m a % 8 = 0
  order : prevOff m a ≤ currOff m a
  used : currOff m a + flags m a ≤ nextOff m a
  last : nextOff m a ≤ a.stateBytes

def sufficient (m : Memory) (a : Args) : Prop :=
  flags m a ≤ currOff m a - prevOff m a ∧ size m a ≤ nextOff m a - currOff m a

instance (m : Memory) (a : Args) : Decidable (sufficient m a) := by unfold sufficient;infer_instance

def bytes (m : Memory) (p n : Nat) := Array.ofFn fun i : Fin n => byteAt m (p+i.val)

def stateAt (m : Memory) (a : Args) : BeaconState (toEthLibPreset a.preset) .glamsterdam :=
  { DecreaseBalance.stateAt a.preset (fun _ => 0) 0 with
    validators := .ofData (Array.replicate (size m a) (IsActiveValidator.validatorAt (fun _ => 0) 0)) (by rfl)
    currentEpochParticipation := fun _ => ⟨bytes m (curr m a) (flags m a), by rfl⟩ }

def output {p f} (s : BeaconState p f) (h : .altair ≤ f) :=
  ((s.previousEpochParticipation h).data, (s.currentEpochParticipation h).data)

def ref (m : Memory) (a : Args) :=
  output (processParticipationFlagUpdates (stateAt m a) (by decide)) (by decide)

def Represents (m : Memory) (a : Args) {f} (s : BeaconState (toEthLibPreset a.preset) f)
    (h : .altair ≤ f) : Prop :=
  s.validators.data.size = size m a ∧ (s.currentEpochParticipation h).data = bytes m (curr m a) (flags m a)

theorem refEq (m : Memory) (a : Args) :
    ref m a = (bytes m (curr m a) (flags m a), Array.replicate (size m a) (0 : UInt8)) := by
  change (_,Array.replicate (Array.replicate (size m a) (IsActiveValidator.validatorAt (fun _ => 0) 0)).size
    (0 : UInt8)) = _
  rw [Array.size_replicate]
  rfl

theorem agrees {m : Memory} {a : Args} {f} {s : BeaconState (toEthLibPreset a.preset) f}
    {h : .altair ≤ f} (hs : Represents m a s h) :
    ref m a = output (processParticipationFlagUpdates s h) h := by
  rw [refEq]
  simp only [output,processParticipationFlagUpdates,hs.1,hs.2]

def Readable (a : Args) (q : Address) := Within a.state a.stateBytes q
def Writable (a : Args) (q : Address) := Within a.out 8 q ∨ Readable a q

def blocks8 (n : Nat) := (n+7)/8
def changed (m : Memory) (a : Args) (q : Address) :=
  Within a.out 8 q ∨ Within (prevCount a) 8 q ∨ Within (currCount a) 8 q ∨
  Within (prev m a) (8 * blocks8 (flags m a)) q ∨ Within (curr m a) (8 * blocks8 (size m a)) q

def result (m : Memory) (a : Args) (status : Nat) (f : Memory) : Prop :=
  if sufficient m a then
    status = 0 ∧ HoldsU64 f a.out 0 ∧ HoldsU64 f (prevCount a) (flags m a) ∧
    HoldsU64 f (currCount a) (size m a) ∧
    (bytes f (prev m a) (flags m a),bytes f (curr m a) (size m a)) = ref m a ∧
    (∀ fork (s : BeaconState (toEthLibPreset a.preset) fork) h, Represents m a s h →
      ref m a = output (processParticipationFlagUpdates s h) h) ∧
    ∀ q, ¬changed m a q → f q = m q
  else status = 1 ∧ f = m

def Post (m : Memory) (a : Args) (status : Nat) (f : Memory) :=
  result m a status f ∧ ∀ q, ¬Writable a q → f q = m q

def spec : Spec Args where
  name := "lantern_process_participation_flag_updates"
  entry := Entry
  readable := fun _ a => Readable a
  writable := fun _ a => Writable a
  state := fun _ a => Readable a
  resourceFootprint := fun _ _ _ => False
  result := result
  sufficient := sufficient
  secret := fun _ _ _ => False
  callees := []
  effects := fun _ _ _ es => es = []
  stackBound
    | .x86_64, _, _ => 8
    | _, _, _ => 0

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a status f _ hs h
  change result m a status f at h
  change sufficient m a at hs
  rw [result,ite_eq_left hs] at h
  rw [h.1]
  decide

abbrev ControlTrace (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry m₁ a → Entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂

end Lantern.Reference.ParticipationFlagUpdates

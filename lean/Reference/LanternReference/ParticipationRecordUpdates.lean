import EthLib.Consensus.Transition.EpochUpdates
import LanternReference.EpochReset
import LanternReference.RecordRoom
import LanternReference.AllZero

namespace Lantern.Reference.ParticipationRecordUpdates

open Lantern.Models Lantern.Contract
open EthLib.Consensus (BeaconState PendingAttestation processParticipationRecordUpdates)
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

def prevOff (m : Memory) (a : Args) := u64At m (a.state + head a.preset)
def currOff (m : Memory) (a : Args) := u64At m (a.state + head a.preset + 16)
def count (m : Memory) (a : Args) := u64At m (a.state + head a.preset + 24)
def prev (m : Memory) (a : Args) := a.state + prevOff m a
def curr (m : Memory) (a : Args) := a.state + currOff m a
def prevCount (a : Args) := a.state + head a.preset + 8
def currCount (a : Args) := a.state + head a.preset + 24

/-- The inclusive size at the beginning of each record is decoded by
ETHLIB byte order. The state owner establishes the independent accessible
extent and the validity of each complete record in the current list. -/
def table (m : Memory) (a : Args) : RecordRoom.Args :=
  ⟨a.preset,curr m a,currCount a,count m a,currOff m a - prevOff m a,0⟩

@[irreducible] def pos (m : Memory) (a : Args) (i : Nat) := RecordRoom.position m (table m a) i
@[irreducible] def span (m : Memory) (a : Args) := pos m a (count m a)

theorem next (m : Memory) (a : Args) (i : Nat) :
    pos m a (i+1) = pos m a i + u64At m (curr m a + pos m a i) :=
  by unfold pos; exact RecordRoom.next m (table m a) i

structure Entry (m : Memory) (a : Args) : Prop extends EpochReset.Entry m a where
  fixed : head a.preset + 160 ≤ prevOff m a
  prevAligned : prevOff m a % 8 = 0
  currAligned : currOff m a % 8 = 0
  order : prevOff m a ≤ currOff m a
  used : currOff m a + span m a ≤ a.stateBytes
  aligned : span m a % 8 = 0
  valid : ∀ i, i < count m a → pos m a i % 8 = 0 ∧ 8 ≤ u64At m (curr m a + pos m a i)

def sufficient (m : Memory) (a : Args) : Prop := span m a ≤ currOff m a - prevOff m a

instance (m : Memory) (a : Args) : Decidable (sufficient m a) := by unfold sufficient;infer_instance

def bytes (m : Memory) (p n : Nat) := Array.ofFn fun i : Fin n => byteAt m (p+i.val)

def ref {p f} (s : BeaconState p f) (h : f < .altair) :=
  processParticipationRecordUpdates s h

/-- Rotation does not interpret record contents. Quantifying over the
encoding includes every choice of padding for a represented list. -/
def Matches (m : Memory) (a : Args) (b : Memory) : Prop :=
  ∀ {fork} (s : BeaconState (toEthLibPreset a.preset) fork) (h : fork < .altair)
    (encode : Array (PendingAttestation (toEthLibPreset a.preset)) → Array UInt8),
    (s.currentEpochAttestations h).data.size = count m a →
    encode (s.currentEpochAttestations h).data = bytes m (curr m a) (span m a) →
    ∃ t, ref s h = .ok t ∧
      HoldsU64 b (prevCount a) (t.previousEpochAttestations h).data.size ∧
      encode (t.previousEpochAttestations h).data = bytes b (prev m a) (span m a) ∧
      HoldsU64 b (currCount a) (t.currentEpochAttestations h).data.size ∧
      (t.currentEpochAttestations h).data = #[]

theorem agrees {m b : Memory} {a : Args}
    (first : HoldsU64 b (prevCount a) (count m a))
    (second : HoldsU64 b (currCount a) 0)
    (copy : bytes b (prev m a) (span m a) = bytes m (curr m a) (span m a)) :
    Matches m a b := by
  intro fork s h encode cnt data
  exact ⟨{ s with previousEpochAttestations := s.currentEpochAttestations
                  currentEpochAttestations := fun _ => ⟨#[],by simp⟩ },
    rfl,cnt.symm ▸ first,data.trans copy.symm,second,rfl⟩

def Readable (a : Args) (q : Address) := Within a.state a.stateBytes q
def Writable (a : Args) (q : Address) := Within a.out 8 q ∨ Readable a q

def blocks8 (n : Nat) := (n+7)/8
def changed (m : Memory) (a : Args) (q : Address) :=
  Within a.out 8 q ∨ Within (prevCount a) 8 q ∨ Within (currCount a) 8 q ∨
  Within (prev m a) (span m a) q

def result (m : Memory) (a : Args) (status : Nat) (f : Memory) : Prop :=
  if sufficient m a then
    status = 0 ∧ HoldsU64 f a.out 0 ∧ HoldsU64 f (prevCount a) (count m a) ∧
    HoldsU64 f (currCount a) 0 ∧
    bytes f (prev m a) (span m a) = bytes m (curr m a) (span m a) ∧
    Matches m a f ∧ ∀ q, ¬changed m a q → f q = m q
  else status = 1 ∧ f = m

def Post (m : Memory) (a : Args) (status : Nat) (f : Memory) :=
  result m a status f ∧ ∀ q, ¬Writable a q → f q = m q

def spec : Spec Args where
  name := "lantern_process_participation_record_updates"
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

end Lantern.Reference.ParticipationRecordUpdates

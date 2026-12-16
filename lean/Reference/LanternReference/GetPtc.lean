import LanternReference.PtcAt
import LanternReference.DecreaseBalance

namespace Lantern.Reference.GetPtc

open Lantern.Contract Lantern.Models
export ComputeEpochAtSlot (toEthLibPreset slotsPerEpoch log2SlotsPerEpoch)
export GetCurrentEpoch (u64At_lt)

set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

structure Args where
  preset : Preset
  state : Nat
  slot : Nat
  config : Nat
  out : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.state,a.slot,a.config,a.out]

def start : Preset → Nat
  | .mainnet => 0x29d740
  | .minimal => 0x2d48

def shift : Preset → Nat
  | .mainnet => 12
  | .minimal => 7

def count (p : Preset) := (toEthLibPreset p).PTC_SIZE.toNat
def width (p : Preset) := 8 * count p
def rows (p : Preset) := 3 * slotsPerEpoch p
def extent (p : Preset) := start p + rows p * width p

structure Entry (_m : Memory) (a : Args) : Prop where
  stateAligned : a.state % 8 = 0
  slotAligned : a.slot % 8 = 0
  configAligned : a.config % 8 = 0
  outAligned : a.out % 8 = 0
  stateFits : Fits a.state (extent a.preset)
  slotFits : Fits a.slot 8
  configFits : Fits a.config 120
  outFits : Fits a.out (width a.preset)
  apartState : Apart a.out (width a.preset) a.state (extent a.preset)
  apartSlot : Apart a.out (width a.preset) a.slot 8
  apartConfig : Apart a.out (width a.preset) a.config 120

def Readable (a : Args) (q : Address) :=
  Within a.state (extent a.preset) q ∨ Within a.slot 8 q ∨ Within a.config 120 q
def Writable (a : Args) (q : Address) := Within a.out (width a.preset) q

def current (m : Memory) (a : Args) := u64At m (a.state+48)
def requested (m : Memory) (a : Args) := u64At m a.slot
def forkEpoch (m : Memory) (a : Args) := u64At m (a.config+112)
def epoch (m : Memory) (a : Args) := requested m a / slotsPerEpoch a.preset
def nowEpoch (m : Memory) (a : Args) := current m a / slotsPerEpoch a.preset
def available (m : Memory) (a : Args) : Prop :=
  forkEpoch m a ≤ epoch m a ∧ nowEpoch m a ≤ epoch m a + 1 ∧ epoch m a ≤ nowEpoch m a + 1

instance (m : Memory) (a : Args) : Decidable (available m a) := by unfold available;infer_instance

def index (m : Memory) (a : Args) :=
  requested m a + slotsPerEpoch a.preset - nowEpoch m a * slotsPerEpoch a.preset

def row (a : Args) (i : Nat) := a.state + start a.preset + i * width a.preset
def source (m : Memory) (a : Args) := row a (index m a)

theorem inRange {m : Memory} {a : Args} (h : available m a) : index m a < rows a.preset := by
  unfold available epoch nowEpoch at h
  unfold index nowEpoch rows
  have sizes : slotsPerEpoch a.preset = 8 ∨ slotsPerEpoch a.preset = 32 := by cases a.preset <;> decide
  rcases sizes with h'|h' <;> rw [h'] at h ⊢ <;> omega

open EthLib.Consensus

def committee (m : Memory) (a : Args) (i : Nat) :
    PayloadTimelinessCommittee (toEthLibPreset a.preset) :=
  Vector.ofFn fun j => UInt64.ofNat (u64At m (row a i + 8*j.val))

def window (m : Memory) (a : Args) : PayloadTimelinessCommitteeWindow (toEthLibPreset a.preset) :=
  .ofVector (Vector.ofFn fun i => committee m a i.val)

def stateAt (m : Memory) (a : Args) : BeaconState (toEthLibPreset a.preset) .glamsterdam :=
  { DecreaseBalance.stateAt a.preset (fun _ => 0) 0 with
    slot := UInt64.ofNat (current m a)
    ptcWindow := fun _ => window m a }

def configAt (m : Memory) (a : Args) :=
  { Config.mainnet with GLOAS_FORK_EPOCH := UInt64.ofNat (forkEpoch m a) }

def Represents (m : Memory) (a : Args) (cfg : Config)
    (st : BeaconState (toEthLibPreset a.preset) .glamsterdam) : Prop :=
  st.slot.toNat = current m a ∧ cfg.GLOAS_FORK_EPOCH.toNat = forkEpoch m a ∧
  (st.ptcWindow (by decide)).elements = (window m a).elements

def ref (m : Memory) (a : Args) :=
  (getPtc (configAt m a) (stateAt m a) (by decide) (UInt64.ofNat (requested m a))).toOption

theorem represented (m : Memory) (a : Args) : Represents m a (configAt m a) (stateAt m a) :=
  ⟨UInt64.toNat_ofNat_of_lt' (show current m a < 2^64 from u64At_lt ..),
   UInt64.toNat_ofNat_of_lt' (show forkEpoch m a < 2^64 from u64At_lt ..),rfl⟩

theorem eval {m : Memory} {a : Args} {cfg : Config}
    {st : BeaconState (toEthLibPreset a.preset) .glamsterdam} (h : Represents m a cfg st) :
    (getPtc cfg st (by decide) (UInt64.ofNat (requested m a))).toOption =
    if available m a then some (committee m a (index m a)) else none := by
  have eq := PtcAt.position st cfg (UInt64.ofNat (requested m a))
    (by cases a.preset <;> decide) (by cases a.preset <;> rfl)
  rw [h.1,h.2.1,UInt64.toNat_ofNat_of_lt' (show requested m a < 2^64 from u64At_lt ..)] at eq
  change _ = if available m a then (index m a,0) else (0,71) at eq
  unfold getPtc
  cases hv : ptcWindowPosition cfg st (UInt64.ofNat (requested m a)) with
  | error e =>
    rw [hv] at eq
    split
    · next hy => rw [ite_eq_left hy] at eq;cases e <;> simp [PtcAt.outcome] at eq
    · rfl
  | ok i =>
    rw [hv] at eq
    split
    · next hy =>
      rw [ite_eq_left hy] at eq
      have hi : i.toNat = index m a := (Prod.mk.inj eq).1
      have lim := inRange hy
      have hn : i.toNat < ((toEthLibPreset a.preset).MIN_SEED_LOOKAHEAD.toNat + 2) *
          (toEthLibPreset a.preset).SLOTS_PER_EPOCH.toNat := by
        rw [hi]
        have eqn : ((toEthLibPreset a.preset).MIN_SEED_LOOKAHEAD.toNat + 2) *
            (toEthLibPreset a.preset).SLOTS_PER_EPOCH.toNat = rows a.preset := by cases a.preset <;> rfl
        rwa [eqn]
      simp only [Bind.bind,Except.bind,h.2.2]
      rw [getElem?_pos (window m a).elements i.toNat hn]
      simp only [window,EthLib.Serialization.Ssz.RootedVector.ofVector,Vector.getElem_ofFn,hi]
      rfl
    · next hy => rw [ite_eq_right hy] at eq;simp [PtcAt.outcome] at eq

theorem refEq (m : Memory) (a : Args) :
    ref m a = if available m a then some (committee m a (index m a)) else none := eval (represented m a)

theorem agrees {m : Memory} {a : Args} {cfg : Config}
    {st : BeaconState (toEthLibPreset a.preset) .glamsterdam} (h : Represents m a cfg st) :
    ref m a = (getPtc cfg st (by decide) (UInt64.ofNat (requested m a))).toOption :=
  (refEq m a).trans (eval h).symm

def result (m : Memory) (a : Args) (status : Nat) (f : Memory) :=
  (∀ cfg st, Represents m a cfg st →
    ref m a = (getPtc cfg st (by decide) (UInt64.ofNat (requested m a))).toOption) ∧
  match ref m a with
  | some c => status = 0 ∧ ∀ i : Fin (count a.preset), HoldsU64 f (a.out + 8*i.val) (c.get i).toNat
  | none => status = 71 ∧ f = m

def spec : Spec Args where
  name := "lantern_get_ptc"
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
  change result m a s f at h
  have hr := h.2
  split at hr <;> rw [hr.1] <;> decide

abbrev ControlTrace (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry m₁ a → Entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂

end Lantern.Reference.GetPtc

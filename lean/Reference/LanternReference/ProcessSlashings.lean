import LanternReference.GetEligibleValidatorIndices
import EthLib.Consensus.Transition.EpochUpdates
import LanternReference.GetTotalActiveBalance

namespace Lantern.Reference.ProcessSlashings

open Lantern.Models Lantern.Contract
open EthLib.Consensus (Validator BeaconState processSlashings)
open GetEligibleValidatorIndices (toEthLibPreset item)

structure Args where
  preset : Preset
  fork : Fork
  state : Nat
  config : Nat
  scratch : Nat
  out : Nat
  extent : Nat
  capacity : Nat
  offset : Nat
  start : Nat
  slot : UInt64
  items : Array Validator
  balances : Array UInt64
  slashes : Nat → UInt64

inductive Mode where
  | phase0 | altair | bellatrix | electra | smallAltair | smallBellatrix | smallElectra
  deriving DecidableEq, Repr

def Args.mode (a : Args) : Mode :=
  match a.preset, a.fork with
  | .mainnet, .phase0 => .phase0
  | .mainnet, .altair => .altair
  | .mainnet, .electra | .mainnet, .fulu | .mainnet, .gloas => .electra
  | .mainnet, _ => .bellatrix
  | .minimal, .phase0 | .minimal, .altair => .smallAltair
  | .minimal, .electra | .minimal, .fulu | .minimal, .gloas => .smallElectra
  | .minimal, _ => .smallBellatrix

def Mode.preset : Mode → Preset
  | .smallAltair | .smallBellatrix | .smallElectra => .minimal
  | _ => .mainnet

def argsList (a : Args) := [a.state,a.config,a.scratch,a.out]

def registry (a : Args) : GetEligibleValidatorIndices.Args :=
  ⟨a.preset,a.fork,a.state,a.scratch,a.extent,a.capacity,a.offset,a.slot,a.items⟩

def Args.validators (a : Args) := a.items.size

def Args.activation (a : Args) (i : Nat) := (item (registry a) i).activationEpoch
def Args.exitEpoch (a : Args) (i : Nat) := (item (registry a) i).exitEpoch
def Args.effective (a : Args) (i : Nat) := (item (registry a) i).effectiveBalance
def withdraw (a : Args) (i : Nat) := (item (registry a) i).withdrawableEpoch.toNat
def slashed (a : Args) (i : Nat) := (item (registry a) i).slashed

def slots : Preset → Nat
  | .mainnet => 32
  | .minimal => 8
def window : Preset → Nat
  | .mainnet => 8192
  | .minimal => 64
def slashOffset : Preset → Nat
  | .mainnet => 0x280148
  | .minimal => 0x1948
def factor (p : Preset) : Fork → Nat
  | .phase0 => if p = .mainnet then 1 else 2
  | .altair => 2
  | _ => 3
def modern : Fork → Bool
  | .electra | .fulu | .gloas => true
  | _ => false
def field (a : Args) := a.state + GetEligibleValidatorIndices.valRef a.preset
def record (a : Args) (i : Nat) := a.state + a.offset + 128*i
def cell (a : Args) (j : Nat) := a.state + a.start + 8*j
def slash (a : Args) (j : Nat) := a.state + slashOffset a.preset + 8*j
def bal (xs : Array UInt64) (j : Nat) := (xs[j]?.getD 0).toNat
def need (a : Args) := 32+8*a.validators
def sufficient (a : Args) := need a ≤ a.capacity
instance (a : Args) : Decidable (sufficient a) := by unfold sufficient;infer_instance
def current (a : Args) := a.slot.toNat / slots a.preset
def active (a : Args) (i : Nat) := (a.activation i).toNat ≤ current a ∧ current a < (a.exitEpoch i).toNat
instance (a : Args) (i : Nat) : Decidable (active a i) := by unfold active;infer_instance
def term (a : Args) (i : Nat) := if active a i then (a.effective i).toNat else 0
def sum (a : Args) : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, i => term a i + sum a n (i+1)
def total (a : Args) := sum a a.validators 0
def stake (a : Args) := max 1000000000 (total a)
def recent (a : Args) : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, i => (a.slashes i).toNat + recent a n (i+1)
def raw (a : Args) := recent a (window a.preset) 0
def scaled (a : Args) := raw a * factor a.preset a.fork
def adjusted (a : Args) := min (scaled a) (stake a)
def rate (a : Args) := if modern a.fork then adjusted a / (stake a / 1000000000) else adjusted a
def divisor (a : Args) := if modern a.fork then 0 else stake a
def due (a : Args) := current a + window a.preset / 2
def selected (a : Args) (i : Nat) := slashed a i && decide (withdraw a i = due a)
def product (a : Args) (i : Nat) := (a.effective i).toNat / 1000000000 * rate a
def penalty (a : Args) (i : Nat) :=
  if modern a.fork then product a i else product a i / stake a * 1000000000
def debit (a : Args) (i : Nat) (xs : Array UInt64) :=
  xs.setIfInBounds i (UInt64.ofNat (bal xs i - penalty a i))
def safe (a : Args) := total a < 2^64 ∧ scaled a < 2^64
def valid (a : Args) (i : Nat) := product a i < 2^64 ∧ penalty a i < 2^64

def Readable (a : Args) (q : Address) := Within a.state a.extent q ∨ Within a.scratch 8 q
def Writable (a : Args) (q : Address) := Within a.out 8 q ∨ Within (cell a 0) (8*a.validators) q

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
  balanceOffset : u64At m (field a+16) = a.start
  balanceCount : u64At m (field a+24) = a.validators
  balancesAligned : a.start%8 = 0
  afterRows : a.offset+128*a.validators ≤ a.start
  fits : a.start+8*a.validators ≤ a.extent
  size : a.balances.size = a.validators
  balances : ∀ j, j < a.validators → u64At m (cell a j) = bal a.balances j
  slashes : ∀ j, j < window a.preset → u64At m (slash a j) = (a.slashes j).toNat

abbrev Pre (a : Args) := BeaconState (toEthLibPreset a.preset) (forkToEthLib a.fork)
abbrev Balances (a : Args) := EthLib.Consensus.Balances (toEthLibPreset a.preset) (forkToEthLib a.fork)

structure Matches (a : Args) (s : Pre a) : Prop where
  slot : s.slot = a.slot
  items : s.validators.data = a.items
  balances : s.balances.data = a.balances
  slashes : ∀ j : Fin (toEthLibPreset a.preset).EPOCHS_PER_SLASHINGS_VECTOR.toNat,
    s.slashings.elements[j] = a.slashes j.val

inductive Pass (a : Args) : Nat → Array UInt64 → Array UInt64 → Nat → Prop
  | done (xs) : Pass a a.validators xs xs 0
  | skip {i xs ys err} (hi : i < a.validators) (no : selected a i = false)
      (tail : Pass a (i+1) xs ys err) : Pass a i xs ys err
  | charge {i xs ys err} (hi : i < a.validators) (yes : selected a i = true)
      (ok : valid a i) (tail : Pass a (i+1) (debit a i xs) ys err) : Pass a i xs ys err
  | overflow {i xs} (hi : i < a.validators) (yes : selected a i = true)
      (bad : ¬valid a i) : Pass a i xs xs 4

def Stored (a : Args) (xs : Array UInt64) (b : Memory) :=
  xs.size = a.validators ∧ ∀ j, j < a.validators → u64At b (cell a j) = bal xs j

def Agreement (a : Args) (xs : Array UInt64) (err : Nat) :=
  ∀ s, Matches a s →
    if err = 0 then ∃ bs : Balances a, bs.data = xs ∧ processSlashings s = .ok { s with balances := bs }
    else (∃ e, processSlashings s = .error (.accessor (.arith e))) ∨
      processSlashings s = .error (.accessor (.balanceOverflow (total a)))

def Result (m : Memory) (a : Args) (st : Nat) (b : Memory) :=
  if sufficient a then
    st = 0 ∧ ∃ xs err, ((safe a ∧ Pass a 0 a.balances xs err) ∨ (¬safe a ∧ xs = a.balances ∧ err = 4)) ∧
      HoldsU64 b a.out err ∧ Stored a xs b ∧ Agreement a xs err
  else st = 1 ∧ b = m

def spec : Spec Args where
  name := "lantern_process_slashings"
  entry := Entry
  readable := fun _ a => Readable a
  writable := fun _ a => Writable a
  state := fun _ a => Within a.state a.extent
  resourceFootprint := fun _ _ _ => False
  result := Result
  sufficient := fun _ a => sufficient a
  secret := fun _ _ _ => False
  callees := []
  effects := fun _ _ _ es => es = []
  stackBound
    | .x86_64, _, _ => 8
    | _, _, _ => 0

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a st b _ h res
  change sufficient a at h
  change Result m a st b at res
  rw [Result,ite_eq_left h] at res
  rw [res.1]
  decide

end Lantern.Reference.ProcessSlashings

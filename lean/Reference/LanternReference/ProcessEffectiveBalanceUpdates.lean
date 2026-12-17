import LanternReference.ProcessEth1Data
import EthLib.Consensus.Transition.EpochUpdates

namespace Lantern.Reference.ProcessEffectiveBalanceUpdates

open Lantern.Models Lantern.Contract
open EthLib.Consensus (BeaconState processEffectiveBalanceUpdates)
export EpochReset (Write)
export GetCurrentEpoch (u64At_lt)
export AppendPendingDeposit (readCongr)
export NodeBuilders (toEthLibPreset fixedBytes)

structure Args where
  preset : Preset
  fork : Fork
  state : Nat
  config : Nat
  scratch : Nat
  out : Nat
  extent : Nat
  work : Nat
  vals : Nat
  bals : Nat
  count : Nat
  bal : Nat → Nat
  eff : Nat → Nat
  cred : Nat → Nat

def argsList (a : Args) := [a.state,a.config,a.scratch,a.out]

inductive Shape where
  | mainnetPre | mainnetPost | minimalPre | minimalPost
  deriving DecidableEq, Repr

def shape (a : Args) : Shape :=
  match a.preset,a.fork with
  | .mainnet, .electra | .mainnet, .fulu | .mainnet, .gloas => .mainnetPost
  | .mainnet, _ => .mainnetPre
  | .minimal, .electra | .minimal, .fulu | .minimal, .gloas => .minimalPost
  | .minimal, _ => .minimalPre

def valRef : Shape → Nat
  | .mainnetPre | .mainnetPost => 0x80128
  | .minimalPre | .minimalPost => 0x1128

def Shape.late : Shape → Bool
  | .mainnetPost | .minimalPost => true
  | _ => false

def headAt (a : Args) := a.state + valRef (shape a)
def cursor (a : Args) (i : Nat) := a.state + a.vals + 128*i
def cell (a : Args) (i : Nat) := cursor a i + 80
def funds (a : Args) (i : Nat) := a.state + a.bals + 8*i

def high (a : Args) (i : Nat) := (shape a).late = true ∧ a.cred i = 2
instance (a : Args) (i : Nat) : Decidable (high a i) := by unfold high; infer_instance
def cap (a : Args) (i : Nat) := if high a i then 2048000000000 else 32000000000

/-- The second checked addition is reached only if the first comparison fails. -/
def safe (b e : Nat) :=
  b + 250000000 < 2^64 ∧ (b + 250000000 < e ∨ e + 1250000000 < 2^64)
def leaves (b e : Nat) := b + 250000000 < e ∨ e + 1250000000 < b
instance (b e : Nat) : Decidable (leaves b e) := by unfold leaves; infer_instance
def adjust (b e limit : Nat) :=
  if leaves b e then min (b - b % 1000000000) limit else e
def target (a : Args) (i : Nat) := adjust (a.bal i) (a.eff i) (cap a i)
def validThrough (a : Args) (n : Nat) := ∀ i, i < n → safe (a.bal i) (a.eff i)
def allValid (a : Args) := validThrough a a.count

structure Entry (m : Memory) (a : Args) : Prop where
  stateFit : Fits a.state a.extent
  configFit : Fits a.config 1928
  workFit : Fits a.scratch a.work
  outFit : Fits a.out 8
  stateAligned : a.state % 8 = 0
  configAligned : a.config % 8 = 0
  workAligned : a.scratch % 8 = 0
  outAligned : a.out % 8 = 0
  stateConfig : Apart a.state a.extent a.config 1928
  stateWork : Apart a.state a.extent a.scratch a.work
  stateOut : Apart a.state a.extent a.out 8
  workConfig : Apart a.scratch a.work a.config 1928
  workOut : Apart a.scratch a.work a.out 8
  outConfig : Apart a.out 8 a.config 1928
  header : 8 ≤ a.work
  fixed : fixedBytes a.preset a.fork ≤ a.vals
  valAligned : a.vals % 8 = 0
  balAligned : a.bals % 8 = 0
  order : a.vals + 128*a.count ≤ a.bals
  fits : a.bals + 8*a.count ≤ a.extent
  stateEq : u64At m a.state = a.extent
  workEq : u64At m a.scratch = a.work
  valsEq : u64At m (headAt a) = a.vals
  countEq : u64At m (headAt a+8) = a.count
  balsEq : u64At m (headAt a+16) = a.bals
  lenEq : u64At m (headAt a+24) = a.count
  balance : ∀ i, i < a.count → u64At m (funds a i) = a.bal i
  effective : ∀ i, i < a.count → u64At m (cell a i) = a.eff i
  credential : ∀ i, i < a.count → u8At m (cursor a i+48) = a.cred i

def Readable (a : Args) (q : Address) := Within a.state a.extent q
def Changed (a : Args) (n : Nat) (q : Address) := ∃ i, i < n ∧ Within (cell a i) 8 q
def Writable (a : Args) (q : Address) := Within a.out 8 q ∨ Changed a a.count q

abbrev StateAt (a : Args) := BeaconState (toEthLibPreset a.preset) (forkToEthLib a.fork)

/-- The projection read by the ETHLIB fold. All other bytes of the state are framed. -/
structure Represents (a : Args) (n : Nat) (s : StateAt a) : Prop where
  sizeV : s.validators.data.size = a.count
  sizeB : s.balances.data.size = a.count
  funds : ∀ i (h : i < s.balances.data.size), s.balances.data[i].toNat = a.bal i
  cred : ∀ i (h : i < s.validators.data.size),
    s.validators.data[i].withdrawalCredentials[0].toNat = a.cred i
  eff : ∀ i (h : i < s.validators.data.size),
    s.validators.data[i].effectiveBalance.toNat = if i < n then target a i else a.eff i

def result (m : Memory) (a : Args) (status : Nat) (f : Memory) : Prop :=
  status = 0 ∧
  ((HoldsU64 f a.out 0 ∧ allValid a ∧ (∀ i, i < a.count → HoldsU64 f (cell a i) (target a i)) ∧
    ∀ s : StateAt a, Represents a 0 s →
      ∃ t, processEffectiveBalanceUpdates s = .ok t ∧ Represents a a.count t) ∨
   (Write m a.out 4 f ∧ ¬allValid a ∧
    ∀ s : StateAt a, Represents a 0 s →
      processEffectiveBalanceUpdates s = .error (.accessor (.arith .overflow))))

def Post (m : Memory) (a : Args) (status : Nat) (f : Memory) :=
  result m a status f ∧ ∀ q, ¬Writable a q → f q = m q

def spec : Spec Args where
  name := "lantern_process_effective_balance_updates"
  entry := Entry
  readable := fun _ a => Readable a
  writable := fun _ a => Writable a
  state := fun _ a => Within a.state a.extent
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
  intro m a status f _ _ h
  have hz : status = 0 := h.1
  rw [hz]
  decide

abbrev ControlTrace (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry m₁ a → Entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂

end Lantern.Reference.ProcessEffectiveBalanceUpdates

import LanternReference.ProcessDepositRequest
import EthLib.Consensus.Mutators

namespace Lantern.Reference.QueueExcessActiveBalance

open Lantern.Models Lantern.Contract
open EthLib.Consensus (Validator PendingDeposit queueExcessActiveBalance)
open EthLib.Serialization.Ssz (withinBound)
export EpochReset (Write)
export GetCurrentEpoch (u64At_lt)
export AppendPendingDeposit (eqBytes readCongr)
export ProcessDepositRequest (pending)

structure Args where
  preset : Preset
  fork : Fork
  state : Nat
  index : Nat
  extent : Nat
  vals : Nat
  bals : Nat
  size : Nat
  start : Nat
  count : Nat
  next : Nat
  pos : Nat
  balance : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.state,a.index]

inductive Shape where
  | mainnetE | mainnetG | minimalE | minimalG
  deriving DecidableEq, Repr

def shape (a : Args) : Shape :=
  match a.preset,a.fork with
  | .mainnet,.gloas => .mainnetG
  | .mainnet,_ => .mainnetE
  | .minimal,.gloas => .minimalG
  | .minimal,_ => .minimalE

def Shape.bits : Shape → Nat
  | .mainnetG | .minimalG => 63
  | _ => 27

def head : Shape → Nat
  | .mainnetG => 0x29c2c8
  | .mainnetE => 0x29c2b8
  | .minimalG => 0x28c8
  | .minimalE => 0x28b8

def balRef : Shape → Nat
  | .mainnetG | .mainnetE => 0x80138
  | .minimalG | .minimalE => 0x1138

def base (a : Args) := a.state + head (shape a)
def header (a : Args) := a.state + balRef (shape a)
def valRef (a : Args) := a.state + (balRef (shape a)-16)
def prevCount (a : Args) := base a + 8
def offset (a : Args) := a.start + a.count * 192
def dst (a : Args) := a.state + offset a
def room (a : Args) := a.next - offset a
def src (a : Args) := a.state + a.vals + a.pos * 128
def cell (a : Args) := a.state + a.bals + a.pos * 8
def threshold : Nat := 32000000000
def limit (a : Args) := NodePending.queueLimit a.preset a.fork .deposits
def space (a : Args) : Prop := withinBound (limit a) (a.count+1) = true ∧ 192 ≤ room a
def sufficient (a : Args) := threshold < a.balance → space a
instance (a : Args) : Decidable (space a) := by unfold space;infer_instance
instance (a : Args) : Decidable (sufficient a) := by unfold sufficient;infer_instance

structure Entry (m : Memory) (a : Args) : Prop where
  era : a.fork = .electra ∨ a.fork = .fulu ∨ a.fork = .gloas
  stateFit : Fits a.state a.extent
  indexFit : Fits a.index 8
  stateAligned : a.state % 8 = 0
  indexAligned : a.index % 8 = 0
  apart : Apart a.state a.extent a.index 8
  fixed : NodePending.fixedBytes a.preset a.fork ≤ a.vals
  valAligned : a.vals % 8 = 0
  balAligned : a.bals % 8 = 0
  startAligned : a.start % 8 = 0
  nextAligned : a.next % 8 = 0
  valid : a.pos < a.size
  registry : a.vals + a.size*128 ≤ a.bals
  balances : a.bals + a.size*8 ≤ a.start
  live : offset a ≤ a.next
  fits : a.next ≤ a.extent
  bounded : withinBound (limit a) a.count
  sizeEq : u64At m a.state = a.extent
  indexEq : u64At m a.index = a.pos
  valsEq : u64At m (valRef a) = a.vals
  valsCount : u64At m (valRef a+8) = a.size
  balsEq : u64At m (header a) = a.bals
  balsCount : u64At m (header a+8) = a.size
  startEq : u64At m (base a) = a.start
  countEq : u64At m (base a+8) = a.count
  nextEq : u64At m (base a+16) = a.next
  balanceEq : u64At m (cell a) = a.balance

def Readable (a : Args) (q : Address) := Within a.state a.extent q ∨ Within a.index 8 q
structure Good (a : Args) : Prop where
  excess : threshold < a.balance
  fits : space a

def Writable (a : Args) (q : Address) :=
  Good a ∧ (Within (prevCount a) 8 q ∨ Within (cell a) 8 q ∨ Within (dst a) 192 q)

abbrev StateAt (a : Args) := EthLib.Consensus.BeaconState (NodePending.toEthLibPreset a.preset)
  (forkToEthLib a.fork)

def Key (m : Memory) (a : Args) (v : Validator) :=
  v.pubkey = ⟨Vector.ofFn fun i => byteAt m (src a+i.val)⟩ ∧
  v.withdrawalCredentials = Vector.ofFn fun i => byteAt m (src a+48+i.val)

def Matches (m f : Memory) (a : Args) : Prop :=
  ∀ (s : StateAt a) (era : .pectra ≤ forkToEthLib a.fork) (v : Validator),
    s.balances.data[a.pos]? = some (UInt64.ofNat a.balance) →
    s.validators.data[a.pos]? = some v → Key m a v →
    (s.pendingDeposits era).data.size = a.count →
    ∃ t, queueExcessActiveBalance s era (UInt64.ofNat a.pos) = .ok t ∧
      t.balances.data[a.pos]? = some (UInt64.ofNat (u64At f (cell a))) ∧
      (t.pendingDeposits era).data =
        (if threshold < a.balance then (s.pendingDeposits era).data.push (pending f (dst a))
          else (s.pendingDeposits era).data) ∧
      HoldsU64 f (prevCount a) (t.pendingDeposits era).data.size

def result (m : Memory) (a : Args) (status : Nat) (f : Memory) : Prop :=
  if sufficient a then status = 0 ∧ Matches m f a else status = 1 ∧ f = m

def Post (m : Memory) (a : Args) (status : Nat) (f : Memory) :=
  result m a status f ∧ ∀ q, ¬Writable a q → f q = m q

def spec : Spec Args where
  name := "lantern_queue_excess_active_balance"
  entry := Entry
  readable := fun _ a => Readable a
  writable := fun _ a => Writable a
  state := fun _ a => Within a.state a.extent
  resourceFootprint := fun _ _ _ => False
  result := result
  sufficient := fun _ => sufficient
  secret := fun _ _ _ => False
  callees := []
  effects := fun _ _ _ es => es = []
  stackBound
    | .x86_64, _, _ => 8
    | _, _, _ => 0

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a status f _ hs h
  change result m a status f at h
  change sufficient a at hs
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

end Lantern.Reference.QueueExcessActiveBalance

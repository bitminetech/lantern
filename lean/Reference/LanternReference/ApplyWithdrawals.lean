import LanternReference.ProcessEth1Data
import LanternReference.WithdrawalAppend
import EthLib.Consensus.Transition.Withdrawals

namespace Lantern.Reference.ApplyWithdrawals

open Lantern.Models Lantern.Contract
open EthLib.Consensus (BeaconState Withdrawal applyWithdrawals isBuilderIndex convertValidatorIndexToBuilderIndex)
export EpochReset (Write)
export GetCurrentEpoch (u64At_lt)
export AppendPendingDeposit (readCongr)
export NodeBuilders (toEthLibPreset fixedBytes)

structure Args where
  preset : Preset
  fork : Fork
  state : Nat
  list : Nat
  extent : Nat
  listBytes : Nat
  bals : Nat
  vals : Nat
  builders : Nat
  size : Nat
  items : Array Withdrawal

def argsList (a : Args) := [a.state,a.list]
def Args.count (a : Args) := a.items.size

inductive Shape where
  | mainnetE | mainnetG | minimalE | minimalG
  deriving DecidableEq, Repr

def shape (a : Args) : Shape :=
  match a.preset,a.fork with
  | .mainnet,.gloas => .mainnetG
  | .mainnet,_ => .mainnetE
  | .minimal,.gloas => .minimalG
  | .minimal,_ => .minimalE

def balRef : Shape → Nat
  | .mainnetG | .mainnetE => 0x80138
  | .minimalG | .minimalE => 0x1138


def buildRef : Shape → Nat
  | .mainnetG | .mainnetE => 0x29c4f8
  | .minimalG | .minimalE => 0x2978

def Shape.active : Shape → Bool
  | .mainnetG | .minimalG => true
  | _ => false

def active (a : Args) := (shape a).active = true
instance (a : Args) : Decidable (active a) := by unfold active;infer_instance

def balHead (a : Args) := a.state+balRef (shape a)
def buildHead (a : Args) := a.state+buildRef (shape a)
def valBase (a : Args) := a.state+a.bals
def buildBase (a : Args) := a.state+a.builders+72
def valCell (a : Args) (k : Nat) := valBase a+8*k
def buildCell (a : Args) (k : Nat) := buildBase a+96*k
def cursor (a : Args) (i : Nat) := a.list+48*i
def item (a : Args) (i : Nat) := a.items[i]?.getD ⟨0,0,Vector.replicate 20 0,0⟩
def raw (a : Args) (i : Nat) := (item a i).validatorIndex.toNat
def amount (a : Args) (i : Nat) := (item a i).amount.toNat
def flag : Nat := 2^40
def marked (a : Args) (i : Nat) := isBuilderIndex (item a i).validatorIndex = true
instance (a : Args) (i : Nat) : Decidable (marked a i) := by unfold marked;infer_instance
def isBuild (a : Args) (i : Nat) := active a ∧ marked a i
instance (a : Args) (i : Nat) : Decidable (isBuild a i) := by unfold isBuild;infer_instance
def builder (a : Args) (i : Nat) := (convertValidatorIndexToBuilderIndex (item a i).validatorIndex).toNat
def valid (a : Args) (i : Nat) := if isBuild a i then builder a i < a.size else raw a i < a.vals
instance (a : Args) (i : Nat) : Decidable (valid a i) := by unfold valid; split <;> infer_instance
def cell (a : Args) (i : Nat) :=
  if isBuild a i then buildCell a (builder a i) else valCell a (raw a i)
def validThrough (a : Args) (n : Nat) : Prop := ∀ i, i < n → valid a i
def allValid (a : Args) := validThrough a a.count
def after (f : Memory) (a : Args) (i : Nat) := u64At f (cell a i) - amount a i

structure Entry (m : Memory) (a : Args) : Prop where
  era : .shapella ≤ forkToEthLib a.fork
  stateFit : Fits a.state a.extent
  listFit : Fits a.list a.listBytes
  stateAligned : a.state % 8 = 0
  listAligned : a.list % 8 = 0
  apart : Apart a.state a.extent a.list a.listBytes
  used : 24 + 48*a.count ≤ a.listBytes
  bound : a.count ≤ (toEthLibPreset a.preset).MAX_WITHDRAWALS_PER_PAYLOAD.toNat
  fixed : fixedBytes a.preset a.fork ≤ a.bals
  aligned : a.bals % 8 = 0
  fits : a.bals+8*a.vals ≤ a.extent
  buildAligned : active a → a.builders % 8 = 0
  order : active a → a.bals+8*a.vals ≤ a.builders
  buildFits : active a → a.builders+96*a.size ≤ a.extent
  extentEq : u64At m a.state = a.extent
  sizeEq : u64At m a.list = a.listBytes
  offsetEq : u64At m (a.list+8) = 24
  countEq : u64At m (a.list+16) = a.count
  balEq : u64At m (balHead a) = a.bals
  valsEq : u64At m (balHead a+8) = a.vals
  buildEq : active a → u64At m (buildHead a) = a.builders
  lenEq : active a → u64At m (buildHead a+8) = a.size
  records : ∀ i, i < a.count → WithdrawalAppend.withdrawalAt m (cursor a i+24) = item a i

def Readable (a : Args) (q : Address) := Within a.state a.extent q ∨ Within a.list a.listBytes q
def Writable (a : Args) (q : Address) :=
  ∃ i, i < a.count ∧ valid a i ∧ Within (cell a i) 8 q

abbrev StateAt (a : Args) := BeaconState (toEthLibPreset a.preset) (forkToEthLib a.fork)

structure Sizes (a : Args) (st : StateAt a) : Prop where
  vals : st.balances.data.size = a.vals
  builders : ∀ h, (st.builders h).data.size = a.size

structure Represents (f : Memory) (a : Args) (st : StateAt a) : Prop extends Sizes a st where
  balance : ∀ k (hk : k < st.balances.data.size), st.balances.data[k].toNat = u64At f (valCell a k)
  funds : ∀ h k (hk : k < (st.builders h).data.size),
    (st.builders h).data[k].balance.toNat = u64At f (buildCell a k)

/-- ETHLIB is run on the full sequence, including repeated indices. Only the targeted
    eight-byte balance cells are writable, and a failed fold changes no state. -/
def result (m : Memory) (a : Args) (status : Nat) (f : Memory) : Prop :=
  (status = 0 ∧ allValid a ∧ ∀ s : StateAt a, Represents m a s →
    ∃ t, applyWithdrawals s a.items = .ok t ∧ Represents f a t) ∨
  (status = 31 ∧ ¬allValid a ∧ f = m ∧ ∀ s : StateAt a, Sizes a s →
    ∃ err, applyWithdrawals s a.items = .error err)

def Post (m : Memory) (a : Args) (status : Nat) (f : Memory) :=
  result m a status f ∧ ∀ q, ¬Writable a q → f q = m q

def spec : Spec Args where
  name := "lantern_apply_withdrawals"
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
  change result m a status f at h
  rcases h with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> decide

abbrev ControlTrace (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry m₁ a → Entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂

end Lantern.Reference.ApplyWithdrawals

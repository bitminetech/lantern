import LanternReference.GetPtc
import LanternReference.WithdrawalAppend
import LanternReference.EpochReset
import LanternReference.AllZero

namespace Lantern.Reference.UpdatePayloadExpectedWithdrawals

open Lantern.Models Lantern.Contract
open EthLib.Consensus (BeaconState Withdrawal updatePayloadExpectedWithdrawals)
export ComputeEpochAtSlot (toEthLibPreset)
export EpochReset (Write)
export GetCurrentEpoch (u64At_lt)

set_option maxHeartbeats 1800000
set_option maxRecDepth 8000

structure Args where
  preset : Preset
  state : Nat
  list : Nat
  stateBytes : Nat
  listBytes : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.state,a.list]

def head : Preset → Nat
  | .mainnet => 0x29d730
  | .minimal => 0x2d38

def prevOff (m : Memory) (a : Args) := u64At m (a.state + head a.preset)
def capacityAt (m : Memory) (a : Args) := u64At m a.state
def count (m : Memory) (a : Args) := u64At m (a.list + 16)
def prev (m : Memory) (a : Args) := a.state + prevOff m a
def curr (a : Args) := a.list + 24
def prevCount (a : Args) := a.state + head a.preset + 8
@[irreducible] def span (m : Memory) (a : Args) := 48 * count m a

structure Entry (m : Memory) (a : Args) : Prop where
  stateFit : Fits a.state a.stateBytes
  stateAligned : a.state % 8 = 0
  listFit : Fits a.list a.listBytes
  listAligned : a.list % 8 = 0
  apart : Apart a.list a.listBytes a.state a.stateBytes
  fixed : GetPtc.extent a.preset ≤ prevOff m a
  prevAligned : prevOff m a % 8 = 0
  order : prevOff m a ≤ capacityAt m a
  size : capacityAt m a ≤ a.stateBytes
  used : 24 + span m a ≤ a.listBytes
  bound : count m a ≤ (toEthLibPreset a.preset).MAX_WITHDRAWALS_PER_PAYLOAD.toNat

def sufficient (m : Memory) (a : Args) : Prop := span m a ≤ capacityAt m a - prevOff m a

instance (m : Memory) (a : Args) : Decidable (sufficient m a) := by unfold sufficient;infer_instance

def rows (m : Memory) (p n : Nat) : Array Withdrawal :=
  Array.ofFn fun i : Fin n => WithdrawalAppend.withdrawalAt m (p+i.val*48)

def ref (m : Memory) (a : Args) (s : BeaconState (toEthLibPreset a.preset) .glamsterdam) :=
  updatePayloadExpectedWithdrawals s (rows m (curr a) (count m a))

def Matches (m : Memory) (a : Args) (b : Memory) : Prop :=
  ∀ s, ∃ t, ref m a s = .ok t ∧
    (t.payloadExpectedWithdrawals (by decide)).data = rows b (prev m a) (count m a)

def Readable (a : Args) (q : Address) :=
  Within a.state a.stateBytes q ∨ Within a.list a.listBytes q
def Writable (a : Args) (q : Address) := Within a.state a.stateBytes q

def blocks8 (n : Nat) := (n+7)/8
def changed (m : Memory) (a : Args) (q : Address) :=
  Within (prevCount a) 8 q ∨ Within (prev m a) (span m a) q

def result (m : Memory) (a : Args) (status : Nat) (f : Memory) : Prop :=
  if sufficient m a then
    status = 0 ∧ HoldsU64 f (prevCount a) (count m a) ∧
    (∀ x < span m a, f (addr (prev m a+x)) = m (addr (curr a+x))) ∧
    Matches m a f ∧ ∀ q, ¬changed m a q → f q = m q
  else status = 1 ∧ f = m

def Post (m : Memory) (a : Args) (status : Nat) (f : Memory) :=
  result m a status f ∧ ∀ q, ¬Writable a q → f q = m q

def spec : Spec Args where
  name := "lantern_update_payload_expected_withdrawals"
  entry := Entry
  readable := fun _ a => Readable a
  writable := fun _ a => Writable a
  state := fun _ a => Writable a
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

end Lantern.Reference.UpdatePayloadExpectedWithdrawals

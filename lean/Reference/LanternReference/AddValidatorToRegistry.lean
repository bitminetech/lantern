import LanternReference.GetValidatorFromDeposit
import LanternReference.StateCopySize

namespace Lantern.Reference.AddValidatorToRegistry

open Lantern.Models Lantern.Contract
open EthLib.Consensus (BeaconState addValidatorToRegistry)
export EpochReset (Write)
export GetCurrentEpoch (u64At_lt)

/-- The extent is supplied independently. The six offsets describe the
boundaries of the active list parts. Phase 0 only uses the first three. -/
structure Args where
  preset : Preset
  fork : Fork
  state : Nat
  key : Nat
  credentials : Nat
  amount : Nat
  extent : Nat
  count : Nat
  val : Nat
  bal : Nat
  prev : Nat
  curr : Nat
  scores : Nat
  stop : Nat
  deriving Repr, DecidableEq

def argsList (a : Args) := [a.state,a.key,a.credentials,a.amount]
def validators : Preset → Nat | .mainnet => 0x80128 | .minimal => 0x1128
def participation : Preset → Nat | .mainnet => 0x290148 | .minimal => 0x1b48
def boundary (p : Preset) (f : Fork) : Nat :=
  if f = .altair ∨ f = .phase0 then 0 else
    (if p = .mainnet then 0x29c258 else 0x2858) + if f = .gloas then 48 else 0
def shift (f : Fork) := if f = .gloas then 63 else 40
def flags (a : Args) := a.fork ≠ .phase0
instance (a : Args) : Decidable (flags a) := by unfold flags;infer_instance
def vh (a : Args) := a.state + validators a.preset
def ph (a : Args) := a.state + participation a.preset
def vhEnd (a : Args) := a.state+a.val+a.count*128
def bhEnd (a : Args) := a.state+a.bal+a.count*8
def previousEnd (a : Args) := a.state+a.prev+a.count
def currentEnd (a : Args) := a.state+a.curr+a.count
def scoreEnd (a : Args) := a.state+a.scores+a.count*8
def Args.deposit (a : Args) : GetValidatorFromDeposit.Args :=
  ⟨a.preset,a.fork,a.key,a.credentials,a.amount,vhEnd a⟩

def Writable (a : Args) := Within a.state a.extent
def Input (a : Args) := GetValidatorFromDeposit.Readable a.deposit
def Readable (a : Args) (q : Address) := Writable a q ∨ Input a q

structure Extra (m : Memory) (a : Args) : Prop where
  currEq : u64At m (ph a+16) = a.curr
  scoresEq : u64At m (ph a+160) = a.scores
  stopEq : u64At m (a.state+boundary a.preset a.fork) = a.stop
  previousCount : u64At m (ph a+8) = a.count
  currentCount : u64At m (ph a+24) = a.count
  scoresCount : u64At m (ph a+168) = a.count
  prevValid : a.prev + a.count ≤ a.curr
  currValid : a.curr + a.count ≤ a.scores
  scoreValid : a.scores + a.count*8 ≤ a.stop
  scoreAligned : a.scores % 8 = 0
  bound : a.stop ≤ a.extent

structure Entry (m : Memory) (a : Args) : Prop where
  stateFit : Fits a.state a.extent
  keyFit : Fits a.key 48
  credFit : Fits a.credentials 32
  amountFit : Fits a.amount 8
  stateAligned : a.state % 8 = 0
  keyAligned : a.key % 8 = 0
  credAligned : a.credentials % 8 = 0
  amountAligned : a.amount % 8 = 0
  keyApart : Apart a.state a.extent a.key 48
  credApart : Apart a.state a.extent a.credentials 32
  amountApart : Apart a.state a.extent a.amount 8
  size : u64At m a.state = a.extent
  fixed : StateCopySize.fixed a.preset a.fork ≤ a.val
  valAligned : a.val % 8 = 0
  balAligned : a.bal % 8 = 0
  valEq : u64At m (vh a) = a.val
  countEq : u64At m (vh a+8) = a.count
  balEq : u64At m (vh a+16) = a.bal
  balanceCount : u64At m (vh a+24) = a.count
  prevEq : u64At m (ph a) = a.prev
  valValid : a.val + a.count*128 ≤ a.bal
  balValid : a.bal + a.count*8 ≤ a.prev
  bound : a.prev ≤ a.extent
  extra : flags a → Extra m a

def basic (a : Args) := a.count < 2^shift a.fork ∧
  a.val + (a.count+1)*128 ≤ a.bal ∧ a.bal + (a.count+1)*8 ≤ a.prev
def extended (a : Args) := a.prev + (a.count+1) ≤ a.curr ∧
  a.curr + (a.count+1) ≤ a.scores ∧ a.scores + (a.count+1)*8 ≤ a.stop
def sufficient (a : Args) := basic a ∧ (flags a → extended a)
instance (a : Args) : Decidable (sufficient a) := by
  unfold sufficient basic extended;infer_instance

abbrev params (a : Args) := GetMaxEffectiveBalance.toEthLibPreset a.preset
abbrev Pre (a : Args) := BeaconState (params a) (forkToEthLib a.fork)

structure Lengths (a : Args) (s : Pre a) : Prop where
  vals : s.validators.data.size = a.count
  balances : s.balances.data.size = a.count
  previous : ∀ h, (s.previousEpochParticipation h).data.size = a.count
  current : ∀ h, (s.currentEpochParticipation h).data.size = a.count
  scores : ∀ h, (s.inactivityScores h).data.size = a.count

def Agrees (m : Memory) (a : Args) := ∀ s : Pre a, Lengths a s →
  let v := GetValidatorFromDeposit.ref m a.deposit
  let amount := UInt64.ofNat (u64At m a.amount)
  ∃ t : Pre a, addValidatorToRegistry s v.pubkey v.withdrawalCredentials amount = .ok t ∧
    t.validators.data = s.validators.data.push v ∧
    t.balances.data = s.balances.data.push amount ∧
    (∀ h, (t.previousEpochParticipation h).data = (s.previousEpochParticipation h).data.push 0) ∧
    (∀ h, (t.currentEpochParticipation h).data = (s.currentEpochParticipation h).data.push 0) ∧
    (∀ h, (t.inactivityScores h).data = (s.inactivityScores h).data.push 0) ∧
    t = { s with validators := t.validators, balances := t.balances
                 previousEpochParticipation := t.previousEpochParticipation
                 currentEpochParticipation := t.currentEpochParticipation
                 inactivityScores := t.inactivityScores }

def ExtraBytes (a : Args) (q : Address) := Within (ph a+8) 8 q ∨ Within (ph a+24) 8 q ∨
  Within (ph a+168) 8 q ∨ Within (previousEnd a) 1 q ∨ Within (currentEnd a) 1 q ∨
  Within (scoreEnd a) 8 q
def Mutated (a : Args) (q : Address) := Within (vh a+8) 8 q ∨ Within (vh a+24) 8 q ∨
  Within (vhEnd a) 128 q ∨ Within (bhEnd a) 8 q ∨ (flags a ∧ ExtraBytes a q)

structure Updated (b : Memory) (a : Args) : Prop where
  previous : byteAt b (previousEnd a) = 0
  current : byteAt b (currentEnd a) = 0
  score : HoldsU64 b (scoreEnd a) 0
  prevCount : HoldsU64 b (ph a+8) (a.count+1)
  currCount : HoldsU64 b (ph a+24) (a.count+1)
  scoreCount : HoldsU64 b (ph a+168) (a.count+1)

structure Success (m : Memory) (a : Args) (b : Memory) : Prop where
  validator : GetValidatorFromDeposit.result m a.deposit 0 b
  balance : HoldsU64 b (bhEnd a) (u64At m a.amount)
  valCount : HoldsU64 b (vh a+8) (a.count+1)
  balCount : HoldsU64 b (vh a+24) (a.count+1)
  extra : flags a → Updated b a
  outside : ∀ q, ¬Mutated a q → b q = m q
  agrees : Agrees m a

def result (m : Memory) (a : Args) (status : Nat) (b : Memory) :=
  if sufficient a then status = Status.OK ∧ Success m a b
  else status = Status.BUFFER_TOO_SMALL ∧ b = m

def spec : Spec Args where
  name := "lantern_add_validator_to_registry"
  entry := Entry
  readable := fun _ a => Readable a
  writable := fun _ a => Writable a
  state := fun _ a => Writable a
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
  intro m a st b _ hs res
  change sufficient a at hs
  change result m a st b at res
  rw [result,ite_eq_left hs] at res
  rw [res.1];decide

abbrev ControlTrace (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry m₁ a → Entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂

end Lantern.Reference.AddValidatorToRegistry

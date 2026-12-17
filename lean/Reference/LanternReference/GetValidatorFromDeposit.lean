import LanternReference.GetMaxEffectiveBalance
import LanternReference.EpochReset
import LanternReference.AppendPendingDeposit
import EthLib.Consensus.Transition.Operations

namespace Lantern.Reference.GetValidatorFromDeposit

open Lantern.Models Lantern.Contract
export EpochReset (Write)
export GetCurrentEpoch (u64At_lt)

structure Args where
  preset : Preset
  fork : Fork
  key : Nat
  credentials : Nat
  amount : Nat
  out : Nat
  deriving Repr, DecidableEq

def argsList (a : Args) := [a.key,a.credentials,a.amount,a.out]

structure Entry (_ : Memory) (a : Args) : Prop where
  keyFit : Fits a.key 48
  keyAligned : a.key % 8 = 0
  credFit : Fits a.credentials 32
  credAligned : a.credentials % 8 = 0
  amountFit : Fits a.amount 8
  amountAligned : a.amount % 8 = 0
  outFit : Fits a.out 128
  outAligned : a.out % 8 = 0
  keyApart : Apart a.out 128 a.key 48
  credApart : Apart a.out 128 a.credentials 32
  amountApart : Apart a.out 128 a.amount 8

def Readable (a : Args) (q : Address) :=
  Within a.key 48 q ∨ Within a.credentials 32 q ∨ Within a.amount 8 q

def Writable (a : Args) (q : Address) := Within a.out 128 q

def ref (m : Memory) (a : Args) :=
  EthLib.Consensus.getValidatorFromDeposit (GetMaxEffectiveBalance.toEthLibPreset a.preset)
    (forkToEthLib a.fork) ⟨Vector.ofFn fun i => byteAt m (a.key+i.val)⟩
    (Vector.ofFn fun i => byteAt m (a.credentials+i.val))
    (UInt64.ofNat (u64At m a.amount))

def result (m : Memory) (a : Args) (status : Nat) (f : Memory) : Prop :=
  status = 0 ∧ HasCompoundingWithdrawalCredential.validatorAt f a.out = ref m a ∧
  HoldsU64 f (a.out+88) 0

def Post (m : Memory) (a : Args) (status : Nat) (f : Memory) :=
  result m a status f ∧ ∀ q, ¬Writable a q → f q = m q

def spec : Spec Args where
  name := "lantern_get_validator_from_deposit"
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
  intro m a status f _ _ h
  change result m a status f at h
  rw [h.1]
  decide

abbrev ControlTrace (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry m₁ a → Entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂

end Lantern.Reference.GetValidatorFromDeposit

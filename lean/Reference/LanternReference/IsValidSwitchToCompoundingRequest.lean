import EthLib.Consensus.Transition.Requests
import LanternReference.PubkeyLookup
import LanternReference.AppendPendingDeposit
import LanternReference.EpochReset
import LanternReference.IsActiveValidator

namespace Lantern.Reference.IsValidSwitchToCompoundingRequest

open Lantern.Models Lantern.Contract
open EthLib.Consensus (BeaconState Validator ConsolidationRequest isValidSwitchToCompoundingRequest findValidatorByPubkey)
export EpochReset (Write)
export GetCurrentEpoch (u64At_lt)
export AppendPendingDeposit (readCongr)
export NodeBuilders (toEthLibPreset fixedBytes)
export ComputeEpochAtSlot (log2SlotsPerEpoch)

/-- The slot and registry are views of the input state. Entry binds both to memory. -/
structure Args where
  preset : Preset
  fork : Fork
  state : Nat
  request : Nat
  out : Nat
  extent : Nat
  offset : Nat
  slot : UInt64
  items : Array Validator

def argsList (a : Args) := [a.state,a.request,a.out]
def Args.count (a : Args) := a.items.size

abbrev Shape := Preset
def shape (a : Args) := a.preset
def valRef : Shape → Nat
  | .mainnet => 0x80128
  | .minimal => 0x1128

def headAt (a : Args) := a.state+valRef (shape a)
def cursor (a : Args) (i : Nat) := a.state+a.offset+128*i
def current (a : Args) := a.slot.toNat >>> log2SlotsPerEpoch (shape a)
def item (a : Args) (i : Nat) := a.items[i]?.getD
  (IsActiveValidator.validatorAt (fun _ => 0) 0)

def requestAt (m : Memory) (b : Nat) : ConsolidationRequest where
  sourceAddress := Vector.ofFn fun i => byteAt m (b+i.val)
  sourcePubkey := PubkeyLookup.pubkey m (b+20)
  targetPubkey := PubkeyLookup.pubkey m (b+68)

structure Entry (m : Memory) (a : Args) : Prop where
  era : a.fork = .electra ∨ a.fork = .fulu ∨ a.fork = .gloas
  stateFit : Fits a.state a.extent
  requestFit : Fits a.request 116
  outFit : Fits a.out 8
  stateAligned : a.state % 8 = 0
  requestAligned : a.request % 8 = 0
  outAligned : a.out % 8 = 0
  apart : Apart a.state a.extent a.out 8
  requestApart : Apart a.request 116 a.out 8
  fixed : fixedBytes a.preset a.fork ≤ a.offset
  aligned : a.offset % 8 = 0
  fits : a.offset+128*a.count ≤ a.extent
  extentEq : u64At m a.state = a.extent
  slotEq : u64At m (a.state+48) = a.slot.toNat
  offsetEq : u64At m (headAt a) = a.offset
  countEq : u64At m (headAt a+8) = a.count
  records : ∀ i, i < a.count → IsActiveValidator.validatorAt m (cursor a i) = item a i


def Readable (a : Args) (q : Address) := Within a.state a.extent q ∨ Within a.request 116 q
def Writable (a : Args) (q : Address) := Within a.out 8 q

abbrev StateAt (a : Args) := BeaconState (toEthLibPreset a.preset) (forkToEthLib a.fork)

/-- The switch branch of ETHLIB processConsolidationRequest, including the
equal-key gate and the first-match lookup performed before the predicate. -/
def reference {a : Args} (st : StateAt a) (req : ConsolidationRequest) : Bool :=
  if req.sourcePubkey == req.targetPubkey then
    match findValidatorByPubkey st req.sourcePubkey with
    | none => false
    | some ix => isValidSwitchToCompoundingRequest st req st.validators.data[ix]
  else false

def viewOn (a : Args) (items : Array Validator) (req : ConsolidationRequest) : Bool :=
  if req.sourcePubkey == req.targetPubkey then
    match items.findFinIdx? (·.pubkey == req.sourcePubkey) with
    | none => false
    | some ix =>
      let v := items[ix]
      EthLib.Consensus.credentialAddress v.withdrawalCredentials == req.sourceAddress &&
        EthLib.Consensus.hasEth1WithdrawalCredential v &&
        EthLib.Consensus.isActiveValidator v (UInt64.ofNat (current a)) &&
        v.exitEpoch == EthLib.Consensus.FAR_FUTURE_EPOCH
  else false

def view (a : Args) := viewOn a a.items

def Answer (m : Memory) (a : Args) (b : Bool) : Prop :=
  view a (requestAt m a.request) = b ∧
  ∀ st : StateAt a, st.slot = a.slot → st.validators.data = a.items →
    reference (a := a) st (requestAt m a.request) = b

def result (m : Memory) (a : Args) (status : Nat) (f : Memory) : Prop :=
  status = 0 ∧ ∃ b : Bool, HoldsU64 f a.out b.toNat ∧ Answer m a b

def Post (m : Memory) (a : Args) (status : Nat) (f : Memory) :=
  result m a status f ∧ ∀ q, ¬Writable a q → f q = m q

def spec : Spec Args where
  name := "lantern_is_valid_switch_to_compounding_request"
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

end Lantern.Reference.IsValidSwitchToCompoundingRequest

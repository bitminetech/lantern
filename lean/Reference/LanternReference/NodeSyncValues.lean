import LanternReference.SeenSize
import EthLib.Consensus.Transition.SyncAggregate
import LanternReference.GetBaseRewardPerIncrement

namespace Lantern.Reference.NodeSyncValues

open Lantern.Models Lantern.Contract
open EthLib.Base

structure Args where
  preset : Preset
  view : Nat
  out : Nat
  total : UInt64
  rate : UInt64
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.view,a.out]

structure Entry (m : Memory) (a : Args) : Prop where
  viewFit : Fits a.view 16
  outFit : Fits a.out 16
  viewAligned : a.view % 8 = 0
  outAligned : a.out % 8 = 0
  apart : Apart a.out 16 a.view 16
  totalEq : u64At m a.view = a.total.toNat
  rateEq : u64At m (a.view+8) = a.rate.toNat
  floor : 1000000000 ≤ a.total.toNat
  bound : a.rate.toNat ≤ 2097152

def Readable (a : Args) (q : Address) := Within a.view 16 q
def Writable (a : Args) (q : Address) := Within a.out 16 q

abbrev presetOf := GetTotalActiveBalance.toEthLibPreset

def increments (a : Args) := a.total.toNat / 1000000000
def base (a : Args) := increments a * a.rate.toNat
def shift : Preset → Nat
  | .mainnet => 19
  | .minimal => 13
def participant (a : Args) := base a / 2 ^ shift a.preset
def proposer (a : Args) := participant a / 7

theorem base_bound {a : Args} (h : a.rate.toNat ≤ 2097152) :
    base a ≤ 18446744073 * 2097152 := by
  have := a.total.toNat_lt
  exact Nat.mul_le_mul (by unfold increments; omega) h

theorem participant_le (a : Args) : participant a ≤ base a := Nat.div_le_self _ _

section
open EthLib.Consensus Uint64

/-- ETHLIB's reward computation after the two fallible accessor calls. -/
def resolved (a : Args) : Except TransitionError Gwei :=
  liftAccessor (liftArith do
    let n ← divChecked a.total (presetOf a.preset).EFFECTIVE_BALANCE_INCREMENT
    let b ← mulChecked a.rate n
    let w ← mulChecked b SYNC_REWARD_WEIGHT
    let s ← divChecked (← divChecked w WEIGHT_DENOMINATOR) (presetOf a.preset).SLOTS_PER_EPOCH
    divChecked s (presetOf a.preset).SYNC_COMMITTEE_SIZE)

theorem rate_bound (a : Args) (lo : 1000000000 ≤ a.total.toNat)
    (hr : getBaseRewardPerIncrement (presetOf a.preset) a.total = .ok a.rate) :
    a.rate.toNat ≤ 2097152 := by
  have sq : 31622 ≤ (integerSquareroot a.total).toNat := by
    have e := IntegerSquareroot.ref_eq_sqrt _ a.total.toNat_lt
    unfold IntegerSquareroot.ref at e
    rw [UInt64.ofNat_toNat] at e
    rw [e]
    exact IntegerSquareroot.le_sqrt_of_sq_le (by omega)
  have nz : integerSquareroot a.total ≠ 0 := by
    intro z;rw [z] at sq;revert sq;decide
  have product : mulChecked (presetOf a.preset).EFFECTIVE_BALANCE_INCREMENT
      (presetOf a.preset).BASE_REWARD_FACTOR = .ok 64000000000 := by cases a.preset <;> rfl
  simp only [getBaseRewardPerIncrement,product,Bind.bind,Except.bind,liftArith,divChecked,
    Except.mapError,ite_eq_right nz,Except.ok.injEq] at hr
  rw [← hr,UInt64.toNat_div]
  exact Nat.le_trans (Nat.div_le_div_left sq (by decide)) (by decide)

theorem rewards (a : Args) (hr : a.rate.toNat ≤ 2097152) :
    resolved a = .ok (UInt64.ofNat (participant a)) ∧
    syncProposerReward (UInt64.ofNat (participant a)) = .ok (UInt64.ofNat (proposer a)) := by
  have hb := base_bound hr
  have hp := participant_le a
  have hi : (a.total / 1000000000).toNat = increments a := UInt64.toNat_div _ 1000000000
  have hmul : a.rate.toNat * (a.total / 1000000000).toNat = base a := by
    rw [hi,Nat.mul_comm];rfl
  have h64 : a.rate.toNat * (a.total / 1000000000).toNat < 2^64 := by omega
  have b : (a.rate * (a.total / 1000000000)).toNat = base a := by
    rw [UInt64.toNat_mul,Nat.mod_eq_of_lt h64,hmul]
  have w : (a.rate * (a.total / 1000000000)).toNat * (2:UInt64).toNat < 2^64 := by
    rw [b,show (2:UInt64).toNat = 2 from rfl];omega
  have p : (UInt64.ofNat (participant a)).toNat = participant a :=
    UInt64.toNat_ofNat_of_lt' (by change participant a < 2^64;omega)
  constructor
  · have unit : (presetOf a.preset).EFFECTIVE_BALANCE_INCREMENT = 1000000000 := by
      cases a.preset <;> rfl
    have slots : (presetOf a.preset).SLOTS_PER_EPOCH ≠ 0 := by cases a.preset <;> decide
    have members : (presetOf a.preset).SYNC_COMMITTEE_SIZE ≠ 0 := by cases a.preset <;> decide
    simp only [resolved,unit,divChecked,mulChecked,Bind.bind,Except.bind,liftAccessor,liftArith,
      Except.mapError,show SYNC_REWARD_WEIGHT = 2 from rfl,show WEIGHT_DENOMINATOR = 64 from rfl,
      ite_eq_right (by decide : (1000000000:UInt64) ≠ 0),ite_eq_right (by decide : (64:UInt64) ≠ 0),
      ite_eq_left h64,ite_eq_left w,ite_eq_right slots,ite_eq_right members,Except.ok.injEq]
    rw [← UInt64.toNat_inj,p,UInt64.toNat_div,UInt64.toNat_div,UInt64.toNat_div,
      UInt64.toNat_mul,Nat.mod_eq_of_lt w,b]
    unfold participant
    cases a.preset
    · change base a * 2 / 64 / 32 / 512 = base a / 524288
      omega
    · change base a * 2 / 64 / 8 / 32 = base a / 8192
      omega
  · have hw : (UInt64.ofNat (participant a)).toNat * PROPOSER_WEIGHT.toNat < 2^64 := by
      rw [p,show PROPOSER_WEIGHT.toNat = 8 from rfl];omega
    simp only [syncProposerReward,liftAccessor,liftArith,mulChecked,divChecked,ite_eq_left hw,
      Bind.bind,Except.bind,Except.mapError,ite_eq_right (by decide : WEIGHT_DENOMINATOR - PROPOSER_WEIGHT ≠ 0),
      Except.ok.injEq]
    rw [← UInt64.toNat_inj,UInt64.toNat_div,UInt64.toNat_mul,Nat.mod_eq_of_lt hw,
      p,UInt64.toNat_ofNat_of_lt' (by change proposer a < 2^64;unfold proposer;omega)]
    change participant a * 8 / 56 = participant a / 7
    omega

theorem agrees (a : Args) {fork : EthLib.Base.Fork} (state : BeaconState (presetOf a.preset) fork)
    (lo : 1000000000 ≤ a.total.toNat) (ht : getTotalActiveBalance state = .ok a.total)
    (hr : getBaseRewardPerIncrement (presetOf a.preset) a.total = .ok a.rate) :
    syncParticipantReward state = .ok (UInt64.ofNat (participant a)) ∧
    syncProposerReward (UInt64.ofNat (participant a)) = .ok (UInt64.ofNat (proposer a)) := by
  have eq := rewards a (rate_bound a lo hr)
  refine ⟨?_,eq.2⟩
  rw [← eq.1]
  simp only [syncParticipantReward,ht,liftAccessor,Except.mapError,Bind.bind,Except.bind,hr]
  rfl
end

def result (_ : Memory) (a : Args) (status : Nat) (f : Memory) : Prop :=
  status = Status.OK ∧ ∃ v w, resolved a = .ok v ∧ EthLib.Consensus.syncProposerReward v = .ok w ∧
    HoldsU64 f a.out v.toNat ∧ HoldsU64 f (a.out+8) w.toNat

def Post (m : Memory) (a : Args) (status : Nat) (f : Memory) :=
  result m a status f ∧ ∀ q, ¬Writable a q → f q = m q

def spec : Spec Args where
  name := "lantern_node_sync_values"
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
  unfold result at h
  rw [h.1];decide

abbrev ControlTrace (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry m₁ a → Entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂

end Lantern.Reference.NodeSyncValues

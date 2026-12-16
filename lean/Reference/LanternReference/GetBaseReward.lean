import LanternReference.GetBaseRewardPerIncrement
import LanternReference.GetCurrentEpoch

namespace Lantern.Reference.GetBaseReward

open Lantern.Contract Lantern.Models
open Lantern.Reference.GetTotalActiveBalance (toEthLibPreset stateAt validatorsCount validatorEffectiveBalance
  expectedTotalActiveBalance sumActiveBalances)

structure Args extends GetTotalActiveBalance.Args where
  index : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.state,a.index,a.scratch,a.out]
def idx (m : Memory) (a : Args) := u64At m a.index
def effective (m : Memory) (a : Args) := validatorEffectiveBalance m a.toArgs (idx m a)

structure Entry (m : Memory) (a : Args) : Prop where
  balance : GetTotalActiveBalance.entry m a.toArgs
  aligned : a.index % 8 = 0
  fits : Fits a.index 8
  output : Apart a.out 8 a.index 8
  scratch : Apart a.scratch a.scratchBytes a.index 8
  valid : idx m a < validatorsCount m a.toArgs
  scaled : a.fork = .phase0 → effective m a * 64 < 2^64

def readable (m : Memory) (a : Args) (q : Address) :=
  GetTotalActiveBalance.readable m a.toArgs q ∨ Within a.index 8 q

def argumentByte (a : Args) (q : Address) :=
  GetTotalActiveBalance.argumentByte a.toArgs q ∨ Within a.index 8 q

/-- Both ETHLIB states read the same validator registry and slot. The epoch, total
and selected validator are independent of the other fields. -/
def phase0 (m : Memory) (a : Args) : EthLib.Consensus.BeaconState (toEthLibPreset a.preset) .phase0 :=
  { GetCurrentEpoch.stateAt a.preset m a.state with
    validators := if h : (stateAt a.preset m a.state).validators.data.size ≤
        (toEthLibPreset a.preset).VALIDATOR_REGISTRY_LIMIT.toNat then
      .ofData (stateAt a.preset m a.state).validators.data (decide_eq_true h)
      else .ofData #[] (by cases a.preset <;> decide) }

def ref (m : Memory) (a : Args) : Except EthLib.Consensus.AccessorError UInt64 := do
  let s := stateAt a.preset m a.state
  let total ← EthLib.Consensus.getTotalActiveBalance s
  let i := UInt64.ofNat (idx m a)
  if a.fork = .phase0 then EthLib.Consensus.getBaseReward (phase0 m a) total i
  else EthLib.Consensus.getBaseReward s total i

def reward (m : Memory) (a : Args) :=
  let total := expectedTotalActiveBalance m a.toArgs
  if a.fork = .phase0 then effective m a * 64 / IntegerSquareroot.ref total / 4
  else effective m a / 1000000000 * GetBaseRewardPerIncrement.reward total

def result (m : Memory) (a : Args) (status : Nat) (f : Memory) : Prop :=
  if GetTotalActiveBalance.scratchSize m a.toArgs < GetTotalActiveBalance.requiredScratchSize m a.toArgs then
    status = Status.BUFFER_TOO_SMALL ∧ GetTotalActiveBalance.preservesOutput m f a.toArgs
  else if 2^64 ≤ sumActiveBalances m a.toArgs then
    status = Status.INVALID_OVERFLOW ∧ GetTotalActiveBalance.preservesOutput m f a.toArgs ∧
    ref m a = .error (.balanceOverflow (sumActiveBalances m a.toArgs))
  else status = Status.OK ∧ ∃ v, ref m a = .ok v ∧ HoldsU64 f a.out v.toNat

def spec : Spec Args where
  name := "lantern_get_base_reward"
  entry := Entry
  readable := readable
  writable := fun _ a => Within a.out 8
  state _ _ _ := False
  resourceFootprint _ _ _ := False
  result := result
  sufficient := fun m a => GetTotalActiveBalance.sufficient m a.toArgs
  secret _ _ _ := False
  callees := "lantern_get_base_reward_per_increment" :: GetBaseRewardPerIncrement.spec.callees
  effects _ _ _ effs := effs = []
  stackBound isa _ a := (if a.fork = .phase0 then 64 else 48 + 48) + GetTotalActiveBalance.stackBytes isa

set_option maxHeartbeats 650000
set_option linter.constructorNameAsVariable false
theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a status f _ enough ok
  dsimp only [spec,GetTotalActiveBalance.sufficient] at enough
  dsimp only [spec,result] at ok
  rw [ite_eq_right (Nat.not_lt.mpr enough)] at ok
  split at ok
  · intro bad
    exact (show Status.INVALID_OVERFLOW ≠ Status.BUFFER_TOO_SMALL by decide) (ok.1.symm.trans bad)
  · intro bad
    exact (show Status.OK ≠ Status.BUFFER_TOO_SMALL by decide) (ok.1.symm.trans bad)

attribute [irreducible] ref

theorem refOverflow (m : Memory) (a : Args) (ov : 2^64 ≤ sumActiveBalances m a.toArgs) :
    ref m a = .error (.balanceOverflow (sumActiveBalances m a.toArgs)) := by
  have h := GetTotalActiveBalance.getTotalActiveBalance_eq m a.toArgs
  rw [ite_eq_left ov] at h
  simp only [ref,h,Bind.bind,Except.bind]

variable {a : Args} {m : Memory}

theorem size (m : Memory) (a : Args) :
    (stateAt a.preset m a.state).validators.data.size = validatorsCount m a.toArgs := by
  simp only [stateAt,EthLib.Serialization.Ssz.RootedForkList.ofData,Array.size_ofFn]
  rfl

theorem validIndex (h : Entry m a) :
    (UInt64.ofNat (idx m a)).toNat < (stateAt a.preset m a.state).validators.data.size := by
  rw [UInt64.toNat_ofNat_of_lt' (show idx m a < 2^64 from IntegerSquareroot.u64At_lt _ _),size m a]
  exact h.valid

theorem registry (h : Entry m a) :
    (phase0 m a).validators.data = (stateAt a.preset m a.state).validators.data := by
  have bound : (stateAt a.preset m a.state).validators.data.size ≤
      (toEthLibPreset a.preset).VALIDATOR_REGISTRY_LIMIT.toNat := by
    rw [size m a]
    exact h.balance.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  unfold phase0
  rw [dite_eq_left bound]
  rfl

theorem effectiveValue (h : Entry m a) :
    ((stateAt a.preset m a.state).validators.data[(UInt64.ofNat (idx m a)).toNat]'(validIndex h)).effectiveBalance.toNat = effective m a := by
  have fit : idx m a < 2^64 := IntegerSquareroot.u64At_lt _ _
  simp only [UInt64.toNat_ofNat_of_lt' fit,stateAt,EthLib.Serialization.Ssz.RootedForkList.ofData,Array.getElem_ofFn]
  exact UInt64.toNat_ofNat_of_lt' (IntegerSquareroot.u64At_lt _ _)

theorem selected (h : Entry m a) :
    ∃ v, EthLib.Consensus.getValidator (stateAt a.preset m a.state) (UInt64.ofNat (idx m a)) = .ok v ∧
      EthLib.Consensus.getValidator (phase0 m a) (UInt64.ofNat (idx m a)) = .ok v ∧
      v.effectiveBalance.toNat = effective m a := by
  have lt := validIndex h
  refine ⟨(stateAt a.preset m a.state).validators.data[(UInt64.ofNat (idx m a)).toNat]'lt,?_,?_,effectiveValue h⟩
  · rw [EthLib.Consensus.getValidator,Array.getElem?_eq_getElem lt]
  · rw [EthLib.Consensus.getValidator,registry h,Array.getElem?_eq_getElem lt]


theorem incrementBound (m : Memory) (a : Args)
    (ok : sumActiveBalances m a.toArgs < 2^64) :
    effective m a / 1000000000 * GetBaseRewardPerIncrement.reward
      (expectedTotalActiveBalance m a.toArgs) < 2^64 := by
  have fit : effective m a < 2^64 := IntegerSquareroot.u64At_lt _ _
  have low : 31622 ≤ IntegerSquareroot.ref (expectedTotalActiveBalance m a.toArgs) := by
    rw [IntegerSquareroot.ref_eq_sqrt _ (GetTotalActiveBalance.expectedTotalActiveBalance_lt m a.toArgs ok)]
    exact IntegerSquareroot.le_sqrt_of_sq_le
      (Nat.le_trans (by decide : 31622*31622 ≤ 1000000000) (Nat.le_max_left _ _))
  have upper : GetBaseRewardPerIncrement.reward (expectedTotalActiveBalance m a.toArgs) ≤ 2100000 := by
    unfold GetBaseRewardPerIncrement.reward GetBaseRewardPerIncrement.numerator
    exact Nat.le_trans (Nat.div_le_div_left low (by decide)) (by decide)
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul (by omega : effective m a / 1000000000 ≤ 18446744073) upper)
    (by decide)

open EthLib.Base.Uint64 (integerSquareroot mulChecked divChecked)
open EthLib.Consensus (getBaseReward getBaseRewardPerIncrement liftArith)

theorem refOk (h : Entry m a) (ok : sumActiveBalances m a.toArgs < 2^64) :
    ∃ v, ref m a = .ok v ∧ v.toNat = reward m a := by
  obtain ⟨v,hg,hp,eff⟩ := selected h
  have total := GetTotalActiveBalance.getTotalActiveBalance_eq m a.toArgs
  rw [ite_eq_right (Nat.not_le_of_lt ok)] at total
  let t := UInt64.ofNat (expectedTotalActiveBalance m a.toArgs)
  have nz : integerSquareroot t ≠ 0 := by
    intro zero
    exact Nat.ne_of_gt (GetBaseRewardPerIncrement.positive m a.toArgs
      (GetTotalActiveBalance.expectedTotalActiveBalance_lt m a.toArgs ok)) (congrArg UInt64.toNat zero)
  have factor : (toEthLibPreset a.preset).BASE_REWARD_FACTOR = 64 := by cases a.preset <;> rfl
  have inc : (toEthLibPreset a.preset).EFFECTIVE_BALANCE_INCREMENT = 1000000000 := by cases a.preset <;> rfl
  by_cases early : a.fork = .phase0
  · have scale : v.effectiveBalance.toNat * (64 : UInt64).toNat < 2^64 := by rw [eff];exact h.scaled early
    refine ⟨v.effectiveBalance * 64 / integerSquareroot t / 4,?_,?_⟩
    · have old : ¬EthLib.Base.Fork.altair ≤ .phase0 := by decide
      dsimp only [t] at nz ⊢
      simp only [ref,total,early,ite_true,getBaseReward,hp,ite_eq_right old,factor,liftArith,
        mulChecked,ite_eq_left scale,divChecked,ite_eq_right nz,Bind.bind,Except.bind,Except.mapError]
      rfl
    · rw [reward,ite_eq_left early,UInt64.toNat_div,UInt64.toNat_div,UInt64.toNat_mul,
        Nat.mod_eq_of_lt scale,eff]
      rfl
  · obtain ⟨w,hw,wval⟩ := GetBaseRewardPerIncrement.refOk ok
    have incOk : getBaseRewardPerIncrement (toEthLibPreset a.preset) t = .ok w := by
      simpa only [GetBaseRewardPerIncrement.ref,total,Bind.bind,Except.bind] using hw
    have scale : (v.effectiveBalance / 1000000000).toNat * w.toNat < 2^64 := by
      rw [UInt64.toNat_div,eff,wval]
      exact incrementBound m a ok
    refine ⟨(v.effectiveBalance / 1000000000) * w,?_,?_⟩
    · have new : EthLib.Base.Fork.altair ≤ .glamsterdam := by decide
      dsimp only [t] at incOk
      simp only [ref,total,ite_eq_right early,getBaseReward,hg,ite_eq_left new,inc,incOk,liftArith,
        mulChecked,ite_eq_left scale,Bind.bind,Except.bind,Except.mapError]
    · rw [reward,ite_eq_right early,UInt64.toNat_mul,Nat.mod_eq_of_lt scale,UInt64.toNat_div,eff,wval]
      rfl

end Lantern.Reference.GetBaseReward

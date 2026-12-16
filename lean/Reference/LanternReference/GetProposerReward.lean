import LanternReference.ValidatorRewardCall
import EthLib.Consensus.Transition.EpochRewards

namespace Lantern.Reference.GetProposerReward

open Lantern.Contract Lantern.Models
open GetTotalActiveBalance (toEthLibPreset sumActiveBalances)

abbrev Args := GetBaseReward.Args
abbrev argsList := GetBaseReward.argsList
abbrev readable := GetBaseReward.readable
abbrev argumentByte := GetBaseReward.argumentByte

structure Entry (m : Memory) (a : Args) : Prop where
  fork : a.fork = .phase0
  base : GetBaseReward.Entry m a

def ref (m : Memory) (a : Args) : Except EthLib.Consensus.AccessorError UInt64 := do
  let amount ← GetBaseReward.ref m a
  pure (EthLib.Consensus.proposerReward (toEthLibPreset a.preset) amount)

def reward (m : Memory) (a : Args) := GetBaseReward.reward m a / 8

def result (m : Memory) (a : Args) (status : Nat) (f : Memory) : Prop :=
  if GetTotalActiveBalance.scratchSize m a.toArgs < GetTotalActiveBalance.requiredScratchSize m a.toArgs then
    status = Status.BUFFER_TOO_SMALL ∧ GetTotalActiveBalance.preservesOutput m f a.toArgs
  else if 2^64 ≤ sumActiveBalances m a.toArgs then
    status = Status.INVALID_OVERFLOW ∧ GetTotalActiveBalance.preservesOutput m f a.toArgs ∧
    ref m a = .error (.balanceOverflow (sumActiveBalances m a.toArgs))
  else status = Status.OK ∧ ∃ v, ref m a = .ok v ∧ HoldsU64 f a.out v.toNat

def spec : Spec Args where
  name := "lantern_get_proposer_reward"
  entry := Entry
  readable := readable
  writable := fun _ a => Within a.out 8
  state _ _ _ := False
  resourceFootprint _ _ _ := False
  result := result
  sufficient := fun m a => GetTotalActiveBalance.sufficient m a.toArgs
  secret _ _ _ := False
  callees := "lantern_get_base_reward" :: GetBaseRewardPerIncrement.spec.callees
  effects _ _ _ effs := effs = []
  stackBound isa _ _ := 32 + 64 + GetTotalActiveBalance.stackBytes isa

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


variable {m n f : Memory} {a : Args}

theorem refOk (h : Entry m a) (ok : sumActiveBalances m a.toArgs < 2^64) :
    ∃ v, ref m a = .ok v ∧ v.toNat = reward m a := by
  obtain ⟨b,he,eq⟩ := GetBaseReward.refOk h.base ok
  refine ⟨EthLib.Consensus.proposerReward (toEthLibPreset a.preset) b,?_,?_⟩
  · unfold ref;rw [he];rfl
  · have d : (toEthLibPreset a.preset).PROPOSER_REWARD_QUOTIENT = 8 := by cases a.preset <;> rfl
    rw [EthLib.Consensus.proposerReward,d,UInt64.toNat_div,eq];rfl

theorem refOverflow (m : Memory) (a : Args) (ov : 2^64 ≤ sumActiveBalances m a.toArgs) :
    ref m a = .error (.balanceOverflow (sumActiveBalances m a.toArgs)) := by
  unfold ref;rw [GetBaseReward.refOverflow m a ov];rfl

open BalanceCall (status)

theorem finish {st : Nat} (h : Entry m a) (same : st = GetBaseReward.code m a)
    (bad : st ≠ Status.OK → GetTotalActiveBalance.preservesOutput m f a.toArgs)
    (good : st = Status.OK → HoldsU64 f a.out (reward m a)) : result m a st f := by
  unfold GetBaseReward.code status at same
  unfold result
  split
  next small =>
    rw [ite_eq_left small] at same
    exact ⟨same,bad (fun x => (by decide : Status.BUFFER_TOO_SMALL ≠ Status.OK) (same.symm.trans x))⟩
  next cap =>
    rw [ite_eq_right cap] at same
    split
    next ov =>
      rw [ite_eq_left ov] at same
      exact ⟨same,bad (fun x => (by decide : Status.INVALID_OVERFLOW ≠ Status.OK) (same.symm.trans x)),
        refOverflow m a ov⟩
    next ok =>
      rw [ite_eq_right ok] at same
      obtain ⟨v,hv,hval⟩ := refOk h (Nat.lt_of_not_ge ok)
      exact ⟨same,v,hv,by rw [hval];exact good same⟩

end Lantern.Reference.GetProposerReward

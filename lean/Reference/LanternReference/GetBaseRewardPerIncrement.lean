import EthLib.Consensus.Participation
import LanternReference.IntegerSquareroot
import LanternReference.GetTotalActiveBalance

namespace Lantern.Reference.GetBaseRewardPerIncrement

open Lantern.Contract Lantern.Models

abbrev Args := GetTotalActiveBalance.Args

def argsList (a : Args) := [a.state,a.scratch,a.out]

structure Entry (m : Memory) (a : Args) : Prop where
  fork : a.fork ≠ .phase0
  balance : GetTotalActiveBalance.entry m a

abbrev readable := GetTotalActiveBalance.readable
abbrev argumentByte := GetTotalActiveBalance.argumentByte

def ref (m : Memory) (a : Args) : Except EthLib.Consensus.AccessorError UInt64 :=
  do
    let total ← EthLib.Consensus.getTotalActiveBalance (GetTotalActiveBalance.stateAt a.preset m a.state)
    EthLib.Consensus.getBaseRewardPerIncrement (GetTotalActiveBalance.toEthLibPreset a.preset) total

def numerator : Nat := 64000000000

def reward (n : Nat) := numerator / IntegerSquareroot.ref n

theorem positive (m : Memory) (a : Args)
    (h : GetTotalActiveBalance.expectedTotalActiveBalance m a < 2^64) :
    0 < IntegerSquareroot.ref (GetTotalActiveBalance.expectedTotalActiveBalance m a) := by
  rw [IntegerSquareroot.ref_eq_sqrt _ h]
  exact IntegerSquareroot.sqrt_pos_of_pos (Nat.le_trans (by decide : 1 ≤ 1000000000) (Nat.le_max_left _ _))

def result (m : Memory) (a : Args) (status : Nat) (f : Memory) : Prop :=
  if GetTotalActiveBalance.scratchSize m a < GetTotalActiveBalance.requiredScratchSize m a then
    status = Status.BUFFER_TOO_SMALL ∧ GetTotalActiveBalance.preservesOutput m f a
  else if 2^64 ≤ GetTotalActiveBalance.sumActiveBalances m a then
    status = Status.INVALID_OVERFLOW ∧ GetTotalActiveBalance.preservesOutput m f a ∧
    ref m a = .error (.balanceOverflow (GetTotalActiveBalance.sumActiveBalances m a))
  else status = Status.OK ∧ ∃ v, ref m a = .ok v ∧ HoldsU64 f a.out v.toNat

def spec : Spec Args where
  name := "lantern_get_base_reward_per_increment"
  entry := Entry
  readable := readable
  writable := fun _ a => Within a.out 8
  state _ _ _ := False
  resourceFootprint _ _ _ := False
  result := result
  sufficient := fun m a => GetTotalActiveBalance.sufficient m a
  secret _ _ _ := False
  callees := "lantern_get_total_active_balance" :: GetTotalActiveBalance.spec.callees ++ ["lantern_integer_squareroot"]
  effects _ _ _ effs := effs = []
  stackBound isa _ _ := 48 + GetTotalActiveBalance.stackBytes isa

set_option maxHeartbeats 310000 in
set_option linter.constructorNameAsVariable false in
theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a status f _ enough ok
  dsimp only [spec,GetTotalActiveBalance.sufficient] at enough
  dsimp only [spec,result] at ok
  rw [ite_eq_right (Nat.not_lt.mpr enough)] at ok
  by_cases ov : 2 ^ 64 ≤ GetTotalActiveBalance.sumActiveBalances m a
  · rw [ite_eq_left ov] at ok
    intro bad
    exact (show Status.INVALID_OVERFLOW ≠ Status.BUFFER_TOO_SMALL by decide) (ok.1.symm.trans bad)
  · rw [ite_eq_right ov] at ok
    intro bad
    exact (show Status.OK ≠ Status.BUFFER_TOO_SMALL by decide) (ok.1.symm.trans bad)

attribute [irreducible] ref

theorem refOverflow (m : Memory) (a : Args)
    (ov : 2^64 ≤ GetTotalActiveBalance.sumActiveBalances m a) :
    ref m a = .error (.balanceOverflow (GetTotalActiveBalance.sumActiveBalances m a)) := by
  have h := GetTotalActiveBalance.getTotalActiveBalance_eq m a
  rw [ite_eq_left ov] at h

  simp only [ref,h,Bind.bind,Except.bind]


theorem refOk {m : Memory} {a : Args} (ok : GetTotalActiveBalance.sumActiveBalances m a < 2^64) :
    ∃ v, ref m a = .ok v ∧ v.toNat = reward (GetTotalActiveBalance.expectedTotalActiveBalance m a) := by
  have h := GetTotalActiveBalance.getTotalActiveBalance_eq m a
  rw [ite_eq_right (Nat.not_le_of_lt ok)] at h
  let total := UInt64.ofNat (GetTotalActiveBalance.expectedTotalActiveBalance m a)
  have nonzero : EthLib.Base.Uint64.integerSquareroot total ≠ 0 := by
    intro hz
    have eq : IntegerSquareroot.ref (GetTotalActiveBalance.expectedTotalActiveBalance m a) = 0 :=
      congrArg UInt64.toNat hz
    exact (Nat.ne_of_gt (positive m a (GetTotalActiveBalance.expectedTotalActiveBalance_lt m a ok))) eq
  have product : EthLib.Base.Uint64.mulChecked
      (GetTotalActiveBalance.toEthLibPreset a.preset).EFFECTIVE_BALANCE_INCREMENT
      (GetTotalActiveBalance.toEthLibPreset a.preset).BASE_REWARD_FACTOR = .ok 64000000000 := by
    cases a.preset <;> rfl
  dsimp only [total] at nonzero
  refine ⟨64000000000 / EthLib.Base.Uint64.integerSquareroot total,?_,?_⟩
  · simp only [ref,h,EthLib.Consensus.getBaseRewardPerIncrement,product,Bind.bind,Except.bind,
      EthLib.Consensus.liftArith,EthLib.Base.Uint64.divChecked,Except.mapError]
    simp only [ite_eq_right nonzero] <;> rfl
  · rw [UInt64.toNat_div]
    rfl

end Lantern.Reference.GetBaseRewardPerIncrement

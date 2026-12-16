import LanternReference.ActivationCall

namespace Lantern.Reference.GetConsolidationChurnLimit

open Lantern.Contract Lantern.Models

abbrev Args := BalanceChurn.Args
abbrev argumentByte := BalanceChurn.argumentByte
abbrev argsList := BalanceChurn.argsList

def divisor (m : Memory) (a : Args) := u64At m (a.config + 1376)

def configAt (m : Memory) (a : Args) :=
  { ActivationChurn.configAt m a with
    CONSOLIDATION_CHURN_LIMIT_QUOTIENT := UInt64.ofNat (divisor m a) }

structure GloasEntry (m : Memory) (a : Args) : Prop where
  fork : a.fork = .gloas
  balance : GetTotalActiveBalance.entry m a.toBalance
  cfg : Fits a.config BalanceChurn.configBytes
  aligned : a.config % 8 = 0
  separate : Apart a.out 8 a.config BalanceChurn.configBytes
  scratch : Apart a.scratch a.scratchBytes a.config BalanceChurn.configBytes
  positive : 0 < divisor m a

def Entry (m : Memory) (a : Args) : Prop :=
  if a.fork = .gloas then GloasEntry m a else BalanceChurn.Entry .balance m a

def readable (m : Memory) (a : Args) (p : Address) : Prop :=
  if a.fork = .gloas then
    GetTotalActiveBalance.readable m a.toBalance p ∨ Within (a.config + 1376) 8 p
  else ActivationChurn.readable .balance m a p

def ref (m : Memory) (a : Args) :=
  if a.fork = .gloas then
    EthLib.Consensus.getConsolidationChurnLimit (configAt m a)
      (GetTotalActiveBalance.stateAt a.preset m a.state)
  else do
    let full ← BalanceChurn.ref .balance m a
    let capped ← ActivationChurn.ref .balance m a
    return full - capped

/-- Earlier forks use only the active balance of the state in the two ETHLIB calls. -/
theorem earlier_eq (m : Memory) (a : Args) (hf : a.fork ≠ .gloas)
    {fork : EthLib.Base.Fork} (old : ¬ .glamsterdam ≤ fork)
    (st : EthLib.Consensus.BeaconState (GetTotalActiveBalance.toEthLibPreset a.preset) fork)
    (total : EthLib.Consensus.getTotalActiveBalance st =
      EthLib.Consensus.getTotalActiveBalance (GetTotalActiveBalance.stateAt a.preset m a.state)) :
    ref m a = EthLib.Consensus.getConsolidationChurnLimit (configAt m a) st := by
  simp only [ref,ite_eq_right hf,EthLib.Consensus.getConsolidationChurnLimit,ite_eq_right old,
    ActivationChurn.ref,BalanceChurn.ref,EthLib.Consensus.getActivationExitChurnLimit,
    EthLib.Consensus.getBalanceChurnLimit,total,configAt,ActivationChurn.configAt]

def rounded (m : Memory) (a : Args) :=
  GetTotalActiveBalance.expectedTotalActiveBalance m a.toBalance / divisor m a / 1000000000 * 1000000000

def difference (m : Memory) (a : Args) :=
  BalanceChurn.rounded .balance m a - ActivationChurn.limit .balance m a

def result (m : Memory) (a : Args) (status : Nat) (f : Memory) : Prop :=
  if GetTotalActiveBalance.scratchSize m a.toBalance < GetTotalActiveBalance.requiredScratchSize m a.toBalance then
    status = Status.BUFFER_TOO_SMALL ∧ GetTotalActiveBalance.preservesOutput m f a.toBalance
  else if 2^64 ≤ GetTotalActiveBalance.sumActiveBalances m a.toBalance then
    status = Status.INVALID_OVERFLOW ∧ GetTotalActiveBalance.preservesOutput m f a.toBalance ∧
    ref m a = .error (.balanceOverflow (GetTotalActiveBalance.sumActiveBalances m a.toBalance))
  else status = Status.OK ∧ ∃ v, ref m a = .ok v ∧ HoldsU64 f a.out v.toNat

def spec : Spec Args where
  name := "lantern_get_consolidation_churn_limit"
  entry := Entry
  readable := readable
  writable := fun _ a => Within a.out 8
  state _ _ _ := False
  resourceFootprint _ _ _ := False
  result := result
  sufficient := fun m a => GetTotalActiveBalance.sufficient m a.toBalance
  secret _ _ _ := False
  callees := (ActivationChurn.spec .balance).name :: (ActivationChurn.spec .balance).callees
  effects _ _ _ effs := effs = []
  stackBound isa _ a := (if a.fork = .gloas then 48 else 160) + GetTotalActiveBalance.stackBytes isa

set_option maxHeartbeats 310000 in
set_option linter.constructorNameAsVariable false in
theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a status f _ enough ok
  dsimp only [spec,GetTotalActiveBalance.sufficient] at enough
  dsimp only [spec,result] at ok
  rw [ite_eq_right (Nat.not_lt.mpr enough)] at ok
  by_cases ov : 2 ^ 64 ≤ GetTotalActiveBalance.sumActiveBalances m a.toBalance
  · rw [ite_eq_left ov] at ok
    intro bad
    exact (show Status.INVALID_OVERFLOW ≠ Status.BUFFER_TOO_SMALL by decide) (ok.1.symm.trans bad)
  · rw [ite_eq_right ov] at ok
    intro bad
    exact (show Status.OK ≠ Status.BUFFER_TOO_SMALL by decide) (ok.1.symm.trans bad)

attribute [irreducible] ref


theorem refOverflow (m : Memory) (a : Args)
    (ov : 2^64 ≤ GetTotalActiveBalance.sumActiveBalances m a.toBalance) :
    ref m a = .error (.balanceOverflow (GetTotalActiveBalance.sumActiveBalances m a.toBalance)) := by
  have h := GetTotalActiveBalance.getTotalActiveBalance_eq m a.toBalance
  rw [ite_eq_left ov] at h
  unfold ref
  split
  · simp only [EthLib.Consensus.getConsolidationChurnLimit,
      ite_eq_left (show EthLib.Base.Fork.glamsterdam ≤ .glamsterdam by decide),h,Bind.bind,Except.bind]
  · rw [BalanceChurn.refOverflow .balance m a ov]
    rfl

theorem earlierOk {m : Memory} {a : Args} (hf : a.fork ≠ .gloas)
    (he : BalanceChurn.Entry .balance m a)
    (ok : GetTotalActiveBalance.sumActiveBalances m a.toBalance < 2^64) :
    ∃ v, ref m a = .ok v ∧ v.toNat = difference m a := by
  obtain ⟨x,hx,ex⟩ := BalanceChurn.refOk he ok
  obtain ⟨y,hy,ey⟩ := ActivationChurn.refOk he ok
  have le : y ≤ x := by
    change y.toNat ≤ x.toNat
    rw [ex,ey]
    exact Nat.min_le_right _ _
  refine ⟨x-y,?_,?_⟩
  · rw [ref,ite_eq_right hf,hx,hy]
    rfl
  · rw [UInt64.toNat_sub_of_le _ _ le,ex,ey]
    rfl

private theorem roundNat (p : Preset) (x : UInt64) :
    (EthLib.Consensus.roundToIncrement (GetTotalActiveBalance.toEthLibPreset p) x).toNat =
      x.toNat / 1000000000 * 1000000000 := by
  have le : x % (GetTotalActiveBalance.toEthLibPreset p).EFFECTIVE_BALANCE_INCREMENT ≤ x := by
    change (x % _).toNat ≤ x.toNat
    rw [UInt64.toNat_mod];exact Nat.mod_le _ _
  unfold EthLib.Consensus.roundToIncrement
  rw [UInt64.toNat_sub_of_le _ _ le,UInt64.toNat_mod,GetTotalActiveBalance.effectiveBalanceIncrement_eq]
  unfold GetTotalActiveBalance.effectiveBalanceIncrement
  omega

theorem refOk {m : Memory} {a : Args} (he : GloasEntry m a)
    (ok : GetTotalActiveBalance.sumActiveBalances m a.toBalance < 2^64) :
    ∃ v, ref m a = .ok v ∧ v.toNat = rounded m a := by
  have h := GetTotalActiveBalance.getTotalActiveBalance_eq m a.toBalance
  rw [ite_eq_right (Nat.not_le_of_lt ok)] at h
  have ht := GetTotalActiveBalance.expectedTotalActiveBalance_lt m a.toBalance ok
  have hq : divisor m a < 2^64 := GetTotalActiveBalance.u64At_lt _ _
  have hn : UInt64.ofNat (divisor m a) ≠ 0 := by
    intro eq
    have hz := congrArg UInt64.toNat eq
    rw [UInt64.toNat_ofNat_of_lt' hq] at hz
    exact (Nat.ne_of_gt he.positive) hz
  refine ⟨EthLib.Consensus.roundToIncrement (GetTotalActiveBalance.toEthLibPreset a.preset)
    (UInt64.ofNat (GetTotalActiveBalance.expectedTotalActiveBalance m a.toBalance) /
      UInt64.ofNat (divisor m a)),?_,?_⟩
  · have hne : (configAt m a).CONSOLIDATION_CHURN_LIMIT_QUOTIENT ≠ 0 := hn
    simp only [ref,ite_eq_left he.fork,EthLib.Consensus.getConsolidationChurnLimit,
      ite_eq_left (show EthLib.Base.Fork.glamsterdam ≤ .glamsterdam by decide),
      h,Bind.bind,Except.bind,EthLib.Consensus.liftArith,EthLib.Base.Uint64.divChecked,
      ite_eq_right hne,Except.mapError,Pure.pure,Except.pure]
    rfl
  · rw [roundNat,UInt64.toNat_div,UInt64.toNat_ofNat_of_lt' ht,UInt64.toNat_ofNat_of_lt' hq]
    rfl

end Lantern.Reference.GetConsolidationChurnLimit

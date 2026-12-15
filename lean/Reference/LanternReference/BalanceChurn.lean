import EthLib.Consensus.Churn
import LanternReference.GetTotalActiveBalance

namespace Lantern.Reference.BalanceChurn

open Lantern.Contract Lantern.Models

/-- Both entry points use the same ABI. Only the fork domain and divisor differ. -/
inductive Kind where
  | balance
  | exit
  deriving Repr, DecidableEq

structure Args extends toBalance : GetTotalActiveBalance.Args where
  config : Nat
  deriving Repr, DecidableEq

def argsList (a : Args) := [a.state, a.config, a.scratch, a.out]

def supported (k : Kind) (f : Fork) : Prop :=
  match k with
  | .balance => f = .electra ∨ f = .fulu ∨ f = .gloas
  | .exit => f = .gloas

def divisorOffset : Kind → Nat
  | .balance => 160
  | .exit => 1368

def configBytes : Nat := 1928

def divisor (k : Kind) (m : Memory) (a : Args) := u64At m (a.config + divisorOffset k)
def minimum (m : Memory) (a : Args) := u64At m (a.config + 176)

def configAt (m : Memory) (a : Args) : EthLib.Consensus.Config :=
  { EthLib.Consensus.Config.mainnet with
    CHURN_LIMIT_QUOTIENT := UInt64.ofNat (divisor .balance m a)
    CHURN_LIMIT_QUOTIENT_GLOAS := UInt64.ofNat (divisor .exit m a)
    MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA := UInt64.ofNat (minimum m a) }

structure Entry (k : Kind) (m : Memory) (a : Args) : Prop where
  fork : supported k a.fork
  balance : GetTotalActiveBalance.entry m a.toBalance
  cfg : Fits a.config configBytes
  aligned : a.config % 8 = 0
  separate : Apart a.out 8 a.config configBytes
  scratch : Apart a.scratch a.scratchBytes a.config configBytes
  positive : 0 < divisor k m a

def readable (k : Kind) (m : Memory) (a : Args) (p : Address) :=
  GetTotalActiveBalance.readable m a.toBalance p ∨
  Within (a.config + divisorOffset k) 8 p ∨ Within (a.config + 176) 8 p

def argumentByte (a : Args) (p : Address) :=
  GetTotalActiveBalance.argumentByte a.toBalance p ∨ Within a.config configBytes p

def ref (k : Kind) (m : Memory) (a : Args) :=
  let state := GetTotalActiveBalance.stateAt a.preset m a.state
  match k with
  | .balance => EthLib.Consensus.getBalanceChurnLimit (configAt m a) state
  | .exit => EthLib.Consensus.getExitChurnLimit (configAt m a) state

def amount (k : Kind) (m : Memory) (a : Args) :=
  max (minimum m a) (GetTotalActiveBalance.expectedTotalActiveBalance m a.toBalance / divisor k m a)

def rounded (k : Kind) (m : Memory) (a : Args) :=
  amount k m a / 1000000000 * 1000000000

def result (k : Kind) (m : Memory) (a : Args) (status : Nat) (f : Memory) : Prop :=
  if GetTotalActiveBalance.scratchSize m a.toBalance < GetTotalActiveBalance.requiredScratchSize m a.toBalance then
    status = Status.BUFFER_TOO_SMALL ∧ GetTotalActiveBalance.preservesOutput m f a.toBalance
  else if 2^64 ≤ GetTotalActiveBalance.sumActiveBalances m a.toBalance then
    status = Status.INVALID_OVERFLOW ∧ GetTotalActiveBalance.preservesOutput m f a.toBalance ∧
    ref k m a = .error (.balanceOverflow (GetTotalActiveBalance.sumActiveBalances m a.toBalance))
  else status = Status.OK ∧ ∃ v, ref k m a = .ok v ∧ HoldsU64 f a.out v.toNat

def spec (k : Kind) : Spec Args where
  name := match k with
    | .balance => "lantern_get_balance_churn_limit"
    | .exit => "lantern_get_exit_churn_limit"
  entry := Entry k
  readable := readable k
  writable := fun _ a => Within a.out 8
  state _ _ _ := False
  resourceFootprint _ _ _ := False
  result := result k
  sufficient := fun m a => GetTotalActiveBalance.sufficient m a.toBalance
  secret _ _ _ := False
  callees := "lantern_get_total_active_balance" :: GetTotalActiveBalance.spec.callees
  effects _ _ _ effs := effs = []
  stackBound isa _ _ := 48 + GetTotalActiveBalance.stackBytes isa

set_option maxHeartbeats 310000 in
set_option linter.constructorNameAsVariable false in
theorem capacity (k : Kind) : (spec k).CapacityRulesOutTooSmall := by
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

theorem refOverflow (k : Kind) (m : Memory) (a : Args)
    (ov : 2^64 ≤ GetTotalActiveBalance.sumActiveBalances m a.toBalance) :
    ref k m a = .error (.balanceOverflow (GetTotalActiveBalance.sumActiveBalances m a.toBalance)) := by
  have h := GetTotalActiveBalance.getTotalActiveBalance_eq m a.toBalance
  rw [ite_eq_left ov] at h
  cases k <;> simp only [ref,EthLib.Consensus.getBalanceChurnLimit,EthLib.Consensus.getExitChurnLimit,
    h,Bind.bind,Except.bind]

private theorem maxNat (x y : UInt64) : (max x y).toNat = max x.toNat y.toNat := by
  change (if x ≤ y then y else x).toNat = _
  split
  next h => exact (Nat.max_eq_right (show x.toNat ≤ y.toNat from h)).symm
  next h => exact (Nat.max_eq_left (Nat.le_of_not_ge (show ¬ x.toNat ≤ y.toNat from h))).symm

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

theorem refOk {k : Kind} {m : Memory} {a : Args} (he : Entry k m a)
    (ok : GetTotalActiveBalance.sumActiveBalances m a.toBalance < 2^64) :
    ∃ v, ref k m a = .ok v ∧ v.toNat = rounded k m a := by
  have h := GetTotalActiveBalance.getTotalActiveBalance_eq m a.toBalance
  rw [ite_eq_right (Nat.not_le_of_lt ok)] at h
  have ht := GetTotalActiveBalance.expectedTotalActiveBalance_lt m a.toBalance ok
  have hq : divisor k m a < 2^64 := GetTotalActiveBalance.u64At_lt _ _
  have hm : minimum m a < 2^64 := GetTotalActiveBalance.u64At_lt _ _
  have hn : UInt64.ofNat (divisor k m a) ≠ 0 := by
    intro eq
    have hz := congrArg UInt64.toNat eq
    rw [UInt64.toNat_ofNat_of_lt' hq] at hz
    exact (Nat.ne_of_gt he.positive) hz
  refine ⟨EthLib.Consensus.roundToIncrement (GetTotalActiveBalance.toEthLibPreset a.preset)
    (max (UInt64.ofNat (minimum m a))
      (UInt64.ofNat (GetTotalActiveBalance.expectedTotalActiveBalance m a.toBalance) / UInt64.ofNat (divisor k m a))),?_,?_⟩
  · cases k
    · have hne : (configAt m a).CHURN_LIMIT_QUOTIENT ≠ 0 := hn
      simp only [ref,EthLib.Consensus.getBalanceChurnLimit,h,Bind.bind,Except.bind,
        EthLib.Consensus.liftArith,EthLib.Base.Uint64.divChecked,ite_eq_right hne,
        Except.mapError,Pure.pure,Except.pure]
      rfl
    · have hne : (configAt m a).CHURN_LIMIT_QUOTIENT_GLOAS ≠ 0 := hn
      simp only [ref,EthLib.Consensus.getExitChurnLimit,h,Bind.bind,Except.bind,
        EthLib.Consensus.liftArith,EthLib.Base.Uint64.divChecked,ite_eq_right hne,
        Except.mapError,Pure.pure,Except.pure]
      rfl
  · rw [roundNat,maxNat,UInt64.toNat_div,UInt64.toNat_ofNat_of_lt' ht,UInt64.toNat_ofNat_of_lt' hm,
      UInt64.toNat_ofNat_of_lt' hq]
    rfl

end Lantern.Reference.BalanceChurn

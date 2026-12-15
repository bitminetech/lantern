import LanternReference.BalanceCall

namespace Lantern.Reference.ActivationChurn

open Lantern.Contract Lantern.Models

abbrev Kind := BalanceChurn.Kind
abbrev Args := BalanceChurn.Args
abbrev Entry := BalanceChurn.Entry
abbrev argumentByte := BalanceChurn.argumentByte
abbrev argsList := BalanceChurn.argsList

def capOffset : Kind → Nat
  | .balance => 184
  | .exit => 1384

def cap (k : Kind) (m : Memory) (a : Args) := u64At m (a.config + capOffset k)

def configAt (m : Memory) (a : Args) :=
  { BalanceChurn.configAt m a with
    MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT := UInt64.ofNat (cap .balance m a)
    MAX_PER_EPOCH_ACTIVATION_CHURN_LIMIT_GLOAS := UInt64.ofNat (cap .exit m a) }

def readable (k : Kind) (m : Memory) (a : Args) (p : Address) :=
  BalanceChurn.readable k m a p ∨ Within (a.config + capOffset k) 8 p

def ref (k : Kind) (m : Memory) (a : Args) :=
  let state := GetTotalActiveBalance.stateAt a.preset m a.state
  match k with
  | .balance => EthLib.Consensus.getActivationExitChurnLimit (configAt m a) state
  | .exit => EthLib.Consensus.getActivationChurnLimit (configAt m a) state

def limit (k : Kind) (m : Memory) (a : Args) := min (cap k m a) (BalanceChurn.rounded k m a)

def result (k : Kind) (m : Memory) (a : Args) (status : Nat) (f : Memory) : Prop :=
  if GetTotalActiveBalance.scratchSize m a.toBalance < GetTotalActiveBalance.requiredScratchSize m a.toBalance then
    status = Status.BUFFER_TOO_SMALL ∧ GetTotalActiveBalance.preservesOutput m f a.toBalance
  else if 2^64 ≤ GetTotalActiveBalance.sumActiveBalances m a.toBalance then
    status = Status.INVALID_OVERFLOW ∧ GetTotalActiveBalance.preservesOutput m f a.toBalance ∧
    ref k m a = .error (.balanceOverflow (GetTotalActiveBalance.sumActiveBalances m a.toBalance))
  else status = Status.OK ∧ ∃ v, ref k m a = .ok v ∧ HoldsU64 f a.out v.toNat

def spec (k : Kind) : Spec Args where
  name := match k with
    | .balance => "lantern_get_activation_exit_churn_limit"
    | .exit => "lantern_get_activation_churn_limit"
  entry := Entry k
  readable := readable k
  writable := fun _ a => Within a.out 8
  state _ _ _ := False
  resourceFootprint _ _ _ := False
  result := result k
  sufficient := fun m a => GetTotalActiveBalance.sufficient m a.toBalance
  secret _ _ _ := False
  callees := (BalanceChurn.spec k).name :: (BalanceChurn.spec k).callees
  effects _ _ _ effs := effs = []
  stackBound isa _ _ := 96 + GetTotalActiveBalance.stackBytes isa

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


theorem viaBalance (k : Kind) (m : Memory) (a : Args) :
    ref k m a = (do
      let x ← BalanceChurn.ref k m a
      pure (min (UInt64.ofNat (cap k m a)) x)) := by
  cases k <;> simp only [ref,BalanceChurn.ref,EthLib.Consensus.getActivationExitChurnLimit,
    EthLib.Consensus.getActivationChurnLimit,EthLib.Consensus.getBalanceChurnLimit,
    EthLib.Consensus.getExitChurnLimit,configAt]

theorem refOverflow (k : Kind) (m : Memory) (a : Args)
    (ov : 2^64 ≤ GetTotalActiveBalance.sumActiveBalances m a.toBalance) :
    ref k m a = .error (.balanceOverflow (GetTotalActiveBalance.sumActiveBalances m a.toBalance)) := by
  rw [viaBalance,BalanceChurn.refOverflow k m a ov]
  rfl

private theorem minNat (x y : UInt64) : (min x y).toNat = min x.toNat y.toNat := by
  change (if x ≤ y then x else y).toNat = _
  split
  next h => exact (Nat.min_eq_left (show x.toNat ≤ y.toNat from h)).symm
  next h => exact (Nat.min_eq_right (Nat.le_of_not_ge (show ¬ x.toNat ≤ y.toNat from h))).symm

theorem refOk {k : Kind} {m : Memory} {a : Args} (he : Entry k m a)
    (ok : GetTotalActiveBalance.sumActiveBalances m a.toBalance < 2^64) :
    ∃ v, ref k m a = .ok v ∧ v.toNat = limit k m a := by
  obtain ⟨v,eq,val⟩ := BalanceChurn.refOk he ok
  refine ⟨min (UInt64.ofNat (cap k m a)) v,?_,?_⟩
  · rw [viaBalance,eq]; rfl
  · have bound : cap k m a < 2^64 := GetTotalActiveBalance.u64At_lt _ _
    rw [minNat,UInt64.toNat_ofNat_of_lt' bound,val]
    rfl

end Lantern.Reference.ActivationChurn

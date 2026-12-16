import LanternReference.GetConsolidationChurnLimit

namespace Lantern.Reference.GloasConsolidation

open Lantern.Contract Lantern.Models

abbrev Args := BalanceChurn.Args
abbrev argumentByte := BalanceChurn.argumentByte
abbrev argsList := BalanceChurn.argsList
abbrev configBytes := BalanceChurn.configBytes
abbrev Kind := Preset

def Entry (_k : Kind) := GetConsolidationChurnLimit.GloasEntry
def divisorOffset (_k : Kind) : Nat := 1376
def divisor (k : Kind) (m : Memory) (a : Args) := u64At m (a.config + divisorOffset k)
def readable (k : Kind) (m : Memory) (a : Args) (p : Address) :=
  GetTotalActiveBalance.readable m a.toBalance p ∨ Within (a.config + divisorOffset k) 8 p
def amount (k : Kind) (m : Memory) (a : Args) :=
  GetTotalActiveBalance.expectedTotalActiveBalance m a.toBalance / divisor k m a
def rounded (k : Kind) (m : Memory) (a : Args) := amount k m a / 1000000000 * 1000000000
def result (_k : Kind) := GetConsolidationChurnLimit.result

def spec (k : Kind) : Spec Args where
  name := "lantern_get_consolidation_churn_limit"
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


open GetTotalActiveBalance
open BalanceCall (status)

theorem finish {m f : Memory} {a : Args} {k : Kind}
    {code : Nat} (st : code = status m a.toBalance) (he : Entry k m a)
    (bad : code ≠ Status.OK → preservesOutput m f a.toBalance)
    (good : code = Status.OK → HoldsU64 f a.out (rounded k m a)) :
    result k m a code f := by
  unfold status at st
  unfold result GetConsolidationChurnLimit.result
  split
  next small =>
    rw [ite_eq_left small] at st
    exact ⟨st,bad (fun h => (by decide : Status.BUFFER_TOO_SMALL ≠ Status.OK) (st.symm.trans h))⟩
  next large =>
    rw [ite_eq_right large] at st
    split
    next ov =>
      rw [ite_eq_left ov] at st
      exact ⟨st,bad (fun h => (by decide : Status.INVALID_OVERFLOW ≠ Status.OK) (st.symm.trans h)),
        GetConsolidationChurnLimit.refOverflow m a ov⟩
    next safe =>
      rw [ite_eq_right safe] at st
      obtain ⟨v,ev,hv⟩ := GetConsolidationChurnLimit.refOk he (Nat.lt_of_not_ge safe)
      exact ⟨st,v,ev,by rw [hv]; exact good st⟩


end Lantern.Reference.GloasConsolidation

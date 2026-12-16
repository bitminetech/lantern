import LanternReference.GetConsolidationChurnLimit

namespace Lantern.Reference.EarlierConsolidation

open Lantern.Contract Lantern.Models

abbrev Args := BalanceChurn.Args
abbrev argsList := BalanceChurn.argsList
abbrev argumentByte := BalanceChurn.argumentByte
abbrev readable := ActivationChurn.readable .balance
abbrev result := GetConsolidationChurnLimit.result
abbrev full := BalanceChurn.rounded .balance
abbrev capped := ActivationChurn.limit .balance
abbrev difference := GetConsolidationChurnLimit.difference

structure Entry (m : Memory) (a : Args) : Prop extends BalanceChurn.Entry .balance m a where
  early : a.fork ≠ .gloas

def spec : Spec Args :=
  { GetConsolidationChurnLimit.spec with
    entry := Entry
    readable := readable
    callees := (ActivationChurn.spec .balance).callees
    stackBound := fun isa _ _ => 96 + GetTotalActiveBalance.stackBytes isa }

theorem capped_le (m : Memory) (a : Args) : capped m a ≤ full m a :=
  Nat.min_le_right _ _

abbrev capOffset := ActivationChurn.capOffset
abbrev cap := ActivationChurn.cap

open GetTotalActiveBalance BalanceCall

theorem finish {m f : Memory} {a : BalanceChurn.Args}
    {code : Nat} (st : code = status m a.toBalance) (he : Entry m a)
    (bad : code ≠ Status.OK → preservesOutput m f a.toBalance)
    (good : code = Status.OK → HoldsU64 f a.out (difference m a)) :
    result m a code f := by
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
      obtain ⟨v,ev,hv⟩ := GetConsolidationChurnLimit.earlierOk he.early he.toEntry (Nat.lt_of_not_ge safe)
      exact ⟨st,v,ev,by rw [hv]; exact good st⟩

end Lantern.Reference.EarlierConsolidation

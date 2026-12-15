import LanternReference.BalanceChurn
import LanternReference.ActiveInputs

namespace Lantern.Reference.BalanceCall

open Lantern.Contract Lantern.Models GetTotalActiveBalance

theorem finish {m f : Memory} {a : BalanceChurn.Args} {k : BalanceChurn.Kind}
    {code : Nat} (st : code = status m a.toBalance) (he : BalanceChurn.Entry k m a)
    (bad : code ≠ Status.OK → preservesOutput m f a.toBalance)
    (good : code = Status.OK → HoldsU64 f a.out (BalanceChurn.rounded k m a)) :
    BalanceChurn.result k m a code f := by
  unfold status at st
  unfold BalanceChurn.result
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
        BalanceChurn.refOverflow k m a ov⟩
    next safe =>
      rw [ite_eq_right safe] at st
      obtain ⟨v,ev,hv⟩ := BalanceChurn.refOk he (Nat.lt_of_not_ge safe)
      exact ⟨st,v,ev,by rw [hv]; exact good st⟩

end Lantern.Reference.BalanceCall

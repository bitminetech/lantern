import LanternReference.GetBaseRewardPerIncrement
import LanternReference.ActiveInputs

namespace Lantern.Reference.GetBaseRewardPerIncrement

open Lantern.Contract Lantern.Models GetTotalActiveBalance BalanceCall

theorem finish {m f : Memory} {a : GetBaseRewardPerIncrement.Args}
    {code : Nat} (st : code = status m a)
    (bad : code ≠ Status.OK → preservesOutput m f a)
    (good : code = Status.OK → HoldsU64 f a.out (reward (expectedTotalActiveBalance m a))) :
    GetBaseRewardPerIncrement.result m a code f := by
  unfold status at st
  unfold GetBaseRewardPerIncrement.result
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
        GetBaseRewardPerIncrement.refOverflow m a ov⟩
    next safe =>
      rw [ite_eq_right safe] at st
      obtain ⟨v,ev,hv⟩ := refOk (Nat.lt_of_not_ge safe)
      exact ⟨st,v,ev,by rw [hv]; exact good st⟩

end Lantern.Reference.GetBaseRewardPerIncrement

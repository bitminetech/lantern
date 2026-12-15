import LanternReference.ActivationChurn

namespace Lantern.Reference.ActivationCall

open Lantern.Contract Lantern.Models BalanceChurn

variable {m n f : Memory} {a : Args} {k : Kind} {tmp code : Nat}

def redirect (a : Args) (tmp : Nat) : Args := ⟨BalanceCall.redirect a.toBalance tmp,a.config⟩

structure Slot (a : Args) (tmp : Nat) : Prop extends BalanceCall.Slot a.toBalance tmp where
  config : Apart tmp 8 a.config configBytes

structure Inputs (k : Kind) (m n : Memory) (a : Args) : Prop where
  base : BalanceCall.Inputs m n a.toBalance
  div : divisor k m a = divisor k n a
  low : minimum m a = minimum n a

private theorem readLE_eq_of_within (m1 m2 : Lantern.Reference.Memory) (a k : Nat)
    (h : ∀ j < k, m1 (BitVec.ofNat 64 (a + j)) = m2 (BitVec.ofNat 64 (a + j))) :
    readLE m1 a k = readLE m2 a k := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    unfold readLE byteAt
    have h0 : m1 (BitVec.ofNat 64 a) = m2 (BitVec.ofNat 64 a) := by simpa using h 0 (by omega)
    rw [h0]; congr 1
    rw [ih (a + 1) (fun j hj => by
      have := h (j + 1) (by omega)
      rwa [show a + 1 + j = a + (j + 1) from by omega])]

theorem configEq (he : Entry k m a) (agree : ∀ p, ActivationChurn.readable k m a p → m p = n p)
    (off : Nat) (ho : off = divisorOffset k ∨ off = 176 ∨ off = ActivationChurn.capOffset k) :
    u64At m (a.config + off) = u64At n (a.config + off) := by
  have cfg : a.config + 1928 ≤ 2^64 := he.cfg
  have d : divisorOffset k ≤ 1368 := by cases k <;> decide
  have c : ActivationChurn.capOffset k ≤ 1384 := by cases k <;> decide
  apply readLE_eq_of_within
  intro i hi
  apply agree
  have inc : Within (a.config + off) 8 (BitVec.ofNat 64 (a.config + off + i)) := by
    unfold Within
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega
  rcases ho with rfl|rfl|rfl
  · exact .inl (.inr (.inl inc))
  · exact .inl (.inr (.inr inc))
  · exact .inr inc

theorem inputs (he : Entry k m a) (same : ∀ p, readable k m a p → m p = n p) :
    Inputs k m n a := by
  have cfg (off : Nat) (ho : off = divisorOffset k ∨ off = 176) :
      u64At m (a.config + off) = u64At n (a.config + off) := by
    have fit : a.config + 1928 ≤ 2^64 := he.cfg
    have d : divisorOffset k ≤ 1368 := by cases k <;> decide
    apply readLE_eq_of_within
    intro i hi
    apply same
    have inc : Within (a.config + off) 8 (BitVec.ofNat 64 (a.config + off + i)) := by
      unfold Within
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
      omega
    rcases ho with rfl|rfl
    · exact .inr (.inl inc)
    · exact .inr (.inr inc)
  exact ⟨BalanceCall.inputs he.balance (fun p hp => same p (.inl hp)),cfg _ (.inl rfl),cfg _ (.inr rfl)⟩

theorem Inputs.readable_iff (h : Inputs k m n a) (tmp : Nat) (p : Address) :
    readable k n (redirect a tmp) p ↔ readable k m a p := by
  unfold readable
  rw [show (redirect a tmp).toBalance = BalanceCall.redirect a.toBalance tmp from rfl,
    h.base.readable_iff]
  rfl

theorem Inputs.enter (h : Inputs k m n a) (he : Entry k m a) (slot : Slot a tmp) :
    Entry k n (redirect a tmp) :=
  ⟨he.fork,h.base.enter he.balance slot.toSlot,he.cfg,he.aligned,slot.config,he.scratch,
    show 0 < divisor k n a from h.div ▸ he.positive⟩

theorem Inputs.amount (h : Inputs k m n a) (tmp : Nat) :
    BalanceChurn.amount k n (redirect a tmp) = BalanceChurn.amount k m a := by
  unfold BalanceChurn.amount GetTotalActiveBalance.expectedTotalActiveBalance
  rw [show (redirect a tmp).toBalance = BalanceCall.redirect a.toBalance tmp from rfl,
    BalanceCall.redirected_sum,← h.base.total,h.div,h.low]
  rfl

theorem Inputs.rounded (h : Inputs k m n a) (tmp : Nat) :
    BalanceChurn.rounded k n (redirect a tmp) = BalanceChurn.rounded k m a := by
  unfold BalanceChurn.rounded
  rw [h.amount]

set_option linter.constructorNameAsVariable false in
theorem Inputs.returned (h : Inputs k m n a) (he : Entry k n (redirect a tmp))
    (ret : result k n (redirect a tmp) code f) :
    code = BalanceCall.status m a.toBalance ∧
    (code = Status.OK → HoldsU64 f tmp (BalanceChurn.rounded k m a)) := by
  have ss : GetTotalActiveBalance.scratchSize n (redirect a tmp).toBalance =
      GetTotalActiveBalance.scratchSize m a.toBalance := h.base.scratch.symm
  have req : GetTotalActiveBalance.requiredScratchSize n (redirect a tmp).toBalance =
      GetTotalActiveBalance.requiredScratchSize m a.toBalance := h.base.required.symm
  have sum : GetTotalActiveBalance.sumActiveBalances n (redirect a tmp).toBalance =
      GetTotalActiveBalance.sumActiveBalances m a.toBalance :=
    (BalanceCall.redirected_sum n _ tmp).trans h.base.total.symm
  unfold result at ret
  unfold BalanceCall.status
  rw [← ss,← req,← sum]
  split at ret
  next small =>
    rw [ite_eq_left small]
    exact ⟨ret.1,fun ok => False.elim ((by decide : Status.BUFFER_TOO_SMALL ≠ Status.OK)
      (ret.1.symm.trans ok))⟩
  next enough =>
    rw [ite_eq_right enough]
    split at ret
    next ov =>
      rw [ite_eq_left ov]
      exact ⟨ret.1,fun ok => False.elim ((by decide : Status.INVALID_OVERFLOW ≠ Status.OK)
        (ret.1.symm.trans ok))⟩
    next safe =>
      rw [ite_eq_right safe]
      obtain ⟨st,x,eq,val⟩ := ret
      obtain ⟨y,eq',value⟩ := refOk he (Nat.lt_of_not_ge safe)
      rw [eq'] at eq
      cases eq
      rw [value,h.rounded] at val
      exact ⟨st,fun _ => val⟩



open GetTotalActiveBalance BalanceCall

theorem finish {m f : Memory} {a : BalanceChurn.Args} {k : BalanceChurn.Kind}
    {code : Nat} (st : code = status m a.toBalance) (he : BalanceChurn.Entry k m a)
    (bad : code ≠ Status.OK → preservesOutput m f a.toBalance)
    (good : code = Status.OK → HoldsU64 f a.out (ActivationChurn.limit k m a)) :
    ActivationChurn.result k m a code f := by
  unfold status at st
  unfold ActivationChurn.result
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
        ActivationChurn.refOverflow k m a ov⟩
    next safe =>
      rw [ite_eq_right safe] at st
      obtain ⟨v,ev,hv⟩ := ActivationChurn.refOk he (Nat.lt_of_not_ge safe)
      exact ⟨st,v,ev,by rw [hv]; exact good st⟩

end Lantern.Reference.ActivationCall

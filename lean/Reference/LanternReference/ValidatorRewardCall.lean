import LanternReference.GetBaseReward
import LanternReference.RewardCall

namespace Lantern.Reference.GetBaseReward

open Lantern.Contract Lantern.Models BalanceCall
open Lantern.Reference.GetTotalActiveBalance (expectedTotalActiveBalance sumActiveBalances
  validatorsPartOffset validatorMemBytes validatorsCount validatorsOffset)

set_option linter.constructorNameAsVariable false
variable {m n f : Memory} {a : Args}

def early (a : Args) := decide (a.fork = .phase0)
def code (m : Memory) (a : Args) := status m a.toArgs
def total (m : Memory) (a : Args) := expectedTotalActiveBalance m a.toArgs

def response (m : Memory) (a : Args) :=
  if early a then total m a else GetBaseRewardPerIncrement.reward (total m a)

def location (m : Memory) (a : Args) :=
  a.state + validatorsPartOffset m a.toArgs + 128 * idx m a + 80

theorem field : effective m a = u64At m (location m a) := rfl

theorem location_fit (h : Entry m a) : Fits (location m a) 8 := by
  have hv := h.valid
  have fit := h.balance.2.2.2.2.1
  unfold Fits validatorMemBytes at fit
  unfold Fits location
  omega

theorem location_read (h : Entry m a) (q : Address) (w : Within (location m a) 8 q) : readable m a q := by
  have v := h.valid
  refine .inl (.inr (.inl ?_))
  unfold Within location at w
  unfold Within validatorMemBytes
  omega

theorem offset_read (q : Address) (w : Within (a.state + validatorsOffset a.preset) 8 q) :
    readable m a q := by
  refine .inl (.inl ?_)
  have fit : validatorsOffset a.preset + 8 ≤ GetTotalActiveBalance.beaconStateMinBytes a.preset :=
    by cases a.preset <;> decide
  unfold Within at *
  omega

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

theorem idxEq (h : Entry m a) (eq : ∀ p, readable m a p → m p = n p) :
    idx m a = idx n a := by
  apply readLE_eq_of_within
  intro j hj
  apply eq
  have fit := h.fits
  unfold Fits at fit
  refine .inr ?_
  unfold Within
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : a.index+j < 2^64)]
  omega

theorem locationEq (h : Entry m a) (eq : ∀ p, readable m a p → m p = n p) :
    location m a = location n a := by
  have same := inputs h.balance (fun p hp => eq p (.inl hp))
  unfold location
  rw [idxEq h eq,same.offset]

theorem safe (st : code m a = Status.OK) : sumActiveBalances m a.toArgs < 2^64 := by
  unfold code status at st
  split at st
  · exact False.elim ((by decide : Status.BUFFER_TOO_SMALL ≠ Status.OK) st)
  split at st
  · exact False.elim ((by decide : Status.INVALID_OVERFLOW ≠ Status.OK) st)
  omega

theorem incrementResult {pos st : Nat} (h : Inputs m n a.toArgs)
    (ret : GetBaseRewardPerIncrement.result n (redirect a.toArgs pos) st f) :
    st = code m a ∧ (st = Status.OK → HoldsU64 f pos (GetBaseRewardPerIncrement.reward (total m a))) := by
  let b := redirect a.toArgs pos
  have sum : sumActiveBalances n b = sumActiveBalances m a.toArgs :=
    (redirected_sum n a.toArgs pos).trans h.total.symm
  change GetBaseRewardPerIncrement.result n b st f at ret
  have hs : code m a = status n b := by
    unfold code status
    rw [h.scratch,h.required,sum]
    rfl
  rw [hs]
  unfold GetBaseRewardPerIncrement.result at ret
  unfold status
  split at ret
  next small =>
    rw [ite_eq_left small]
    exact ⟨ret.1,fun ok => False.elim ((by decide : Status.BUFFER_TOO_SMALL ≠ Status.OK) (ret.1.symm.trans ok))⟩
  next cap =>
    rw [ite_eq_right cap]
    split at ret
    next ov =>
      rw [ite_eq_left ov]
      exact ⟨ret.1,fun ok => False.elim ((by decide : Status.INVALID_OVERFLOW ≠ Status.OK) (ret.1.symm.trans ok))⟩
    next ok =>
      rw [ite_eq_right ok]
      obtain ⟨statusOk,x,hx,out⟩ := ret
      obtain ⟨y,hy,hval⟩ := GetBaseRewardPerIncrement.refOk (Nat.lt_of_not_ge ok)
      cases hx.symm.trans hy
      rw [hval] at out
      unfold expectedTotalActiveBalance at out
      rw [sum] at out
      exact ⟨statusOk,fun _ => out⟩

theorem finish {st : Nat} (h : Entry m a) (same : st = code m a)
    (bad : st ≠ Status.OK → GetTotalActiveBalance.preservesOutput m f a.toArgs)
    (good : st = Status.OK → HoldsU64 f a.out (reward m a)) : result m a st f := by
  unfold code status at same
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

end Lantern.Reference.GetBaseReward

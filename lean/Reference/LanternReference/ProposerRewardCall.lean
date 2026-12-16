import LanternReference.GetProposerReward

namespace Lantern.Reference.GetProposerReward

open Lantern.Contract Lantern.Models
open BalanceCall (Inputs inputs status Slot)
open GetBaseReward (idx effective location)
open GetTotalActiveBalance (validatorsCount sumActiveBalances expectedTotalActiveBalance)

set_option maxHeartbeats 850000
set_option linter.constructorNameAsVariable false
variable {m n f : Memory} {a : Args} {b : Nat}

def redirect (a : Args) (b : Nat) : Args := {a with out := b}

structure Room (a : Args) (b : Nat) : Prop where
  slot : Slot a.toArgs b
  index : Apart b 8 a.index 8

structure Same (m n : Memory) (a : Args) : Prop where
  active : Inputs m n a.toArgs
  index : idx m a = idx n a
  balance : effective m a = effective n a

theorem same (h : Entry m a) (read : ∀ p, readable m a p → m p = n p) : Same m n a := by
  have inp := inputs h.base.balance (fun p hp => read p (.inl hp))
  have eq := GetBaseReward.idxEq h.base read
  refine ⟨inp,eq,?_⟩
  unfold effective
  rw [inp.effective _ h.base.valid,eq]

theorem Same.readableEq (eq : Same m n a) (p : Address) : readable m a p ↔ readable n a p :=
  or_congr (eq.active.readable_iff a.out p).symm Iff.rfl

theorem Same.enter (eq : Same m n a) (h : Entry m a) (r : Room a b) :
    GetBaseReward.Entry n (redirect a b) := by
  refine ⟨eq.active.enter h.base.balance r.slot,h.base.aligned,h.base.fits,r.index,h.base.scratch,?_,?_⟩
  · change idx n a < validatorsCount n a.toArgs
    rw [← eq.index,← eq.active.count]
    exact h.base.valid
  · change a.fork = .phase0 → effective n a * 64 < 2^64
    rw [← eq.balance];exact h.base.scaled

theorem Same.statusEq (eq : Same m n a) (b : Nat) :
    GetBaseReward.code m a = GetBaseReward.code n (redirect a b) := by
  change status m a.toArgs = status n (BalanceCall.redirect a.toArgs b)
  rw [eq.active.status_eq]
  unfold status;rw [BalanceCall.redirected_sum];rfl

theorem Same.rewardEq (eq : Same m n a) (h : Entry m a) (b : Nat) :
    GetBaseReward.reward m a = GetBaseReward.reward n (redirect a b) := by
  have total : expectedTotalActiveBalance n (redirect a b).toArgs = expectedTotalActiveBalance m a.toArgs := by
    unfold expectedTotalActiveBalance
    rw [show (redirect a b).toArgs = BalanceCall.redirect a.toArgs b from rfl,
      BalanceCall.redirected_sum,eq.active.total]
  unfold GetBaseReward.reward
  dsimp only
  rw [total,show (redirect a b).fork = a.fork from rfl,ite_eq_left h.fork,ite_eq_left h.fork,eq.balance]
  rfl

theorem returned {st : Nat} (h : Entry m a) (eq : Same m n a) (r : Room a b)
    (ret : GetBaseReward.result n (redirect a b) st f) :
    st = GetBaseReward.code m a ∧ (st = Status.OK → HoldsU64 f b (GetBaseReward.reward m a)) := by
  rw [eq.statusEq b,eq.rewardEq h b]
  unfold GetBaseReward.code status GetBaseReward.result at *
  split at ret
  next small =>
    rw [ite_eq_left small]
    exact ⟨ret.1,fun z => False.elim ((by decide : Status.BUFFER_TOO_SMALL ≠ Status.OK) (ret.1.symm.trans z))⟩
  next room =>
    rw [ite_eq_right room]
    split at ret
    next ov =>
      rw [ite_eq_left ov]
      exact ⟨ret.1,fun z => False.elim ((by decide : Status.INVALID_OVERFLOW ≠ Status.OK) (ret.1.symm.trans z))⟩
    next ok =>
      rw [ite_eq_right ok]
      obtain ⟨success,v,hv,value⟩ := ret
      obtain ⟨w,hw,hval⟩ := GetBaseReward.refOk (eq.enter h r) (Nat.lt_of_not_ge ok)
      cases hv.symm.trans hw
      rw [hval] at value
      exact ⟨success,fun _ => value⟩

end Lantern.Reference.GetProposerReward

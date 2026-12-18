import LanternProofs.ChurnUpdateResult

namespace Lantern.Proofs.ChurnUpdate
open Lantern.Reference Lantern.Reference.ChurnUpdate Lantern.Models
variable {m n b : Memory} {a : Args} {q : Address} {tmp : Nat}

set_option maxHeartbeats 1000000
set_option linter.constructorNameAsVariable false

structure SameConsolidation (m n : Memory) (a : Args) : Prop where
  limits : ActivationCall.Inputs .balance m n a.toLimit
  div : GetConsolidationChurnLimit.divisor m a.toLimit = GetConsolidationChurnLimit.divisor n a.toLimit
  cap : ActivationChurn.cap .balance m a.toLimit = ActivationChurn.cap .balance n a.toLimit
  amount : u64At m a.amount = u64At n a.amount
  earliest : u64At m (queue .consolidation a + 8) = u64At n (queue .consolidation a + 8)
  left : u64At m (queue .consolidation a) = u64At n (queue .consolidation a)

theorem sameConsolidation (e : Entry .consolidation m a) (agree : ∀ q, readable a q → m q = n q) :
    SameConsolidation m n a := by
  have fq := queueFit e
  have fc : Fits a.config 1928 := cfgFit e
  unfold Fits at fq fc
  refine ⟨⟨BalanceCall.inputs (active e) (fun p h => agree p (activeRead e h)),
    copy64 (p := a.config+160) (by unfold Fits;omega) (fun p h => agree p (cfgRead (by decide) h)),
    copy64 (p := a.config+176) (by unfold Fits;omega) (fun p h => agree p (cfgRead (by decide) h))⟩,
    copy64 (p := a.config+1376) (by unfold Fits;omega) (fun p h => agree p (cfgRead (by decide) h)),
    copy64 (p := a.config+184) (by unfold Fits;omega) (fun p h => agree p (cfgRead (by decide) h)),
    copy64 e.amountFit (fun p h => agree p (.inr (.inr (.inr h)))),?_,?_⟩
  · apply copy64 (by unfold Fits;omega)
    intro p hp
    exact agree p (.inl (queueIn e (by unfold Within at hp ⊢;omega)))
  · apply copy64 (by unfold Fits;omega)
    intro p hp
    exact agree p (.inl (queueIn e (by unfold Within at hp ⊢;omega)))


theorem SameConsolidation.enter (eq : SameConsolidation m n a) (e : Entry .consolidation m a)
    (slot : ActivationCall.Slot a.toLimit tmp) :
    GetConsolidationChurnLimit.Entry n (childArgs a tmp) := by
  have h : GetConsolidationChurnLimit.Entry m a.toLimit := e.limit
  unfold GetConsolidationChurnLimit.Entry at h ⊢
  rw [show (childArgs a tmp).fork = a.fork from rfl]
  split
  next g =>
    rw [ite_eq_left g] at h
    exact ⟨g,eq.limits.base.enter h.balance slot.toSlot,h.cfg,h.aligned,slot.config,h.scratch,
      show 0 < GetConsolidationChurnLimit.divisor n a.toLimit from eq.div ▸ h.positive⟩
  next g =>
    rw [ite_eq_right g] at h
    exact eq.limits.enter h slot

theorem SameConsolidation.read (eq : SameConsolidation m n a) (e : Entry .consolidation m a)
    (r : GetConsolidationChurnLimit.readable n (childArgs a tmp) q) : readable a q := by
  unfold GetConsolidationChurnLimit.readable at r
  rw [show (childArgs a tmp).fork = a.fork from rfl] at r
  split at r
  · rcases r with act|d
    · exact activeRead e ((eq.limits.base.readable_iff tmp q).mp act)
    · exact cfgRead (off:=1376) (by decide) d
  · rcases r with rd|cap
    · rcases (eq.limits.readable_iff tmp q).mp rd with act|d|lo
      · exact activeRead e act
      · exact cfgRead (off:=160) (by decide) d
      · exact cfgRead (off:=176) (by decide) lo
    · exact cfgRead (off:=184) (by decide) cap

theorem SameConsolidation.status (eq : SameConsolidation m n a) (t : Nat) :
    BalanceCall.status n (childArgs a t).toBalance = BalanceCall.status m a.toBalance := by
  rw [eq.limits.base.status_eq]
  unfold BalanceCall.status
  rw [show (childArgs a t).toBalance = BalanceCall.redirect a.toBalance t from rfl,
    BalanceCall.redirected_sum]
  rfl


theorem SameConsolidation.lateRate (eq : SameConsolidation m n a) (t : Nat) :
    GetConsolidationChurnLimit.rounded n (childArgs a t) =
    GetConsolidationChurnLimit.rounded m a.toLimit := by
  unfold GetConsolidationChurnLimit.rounded GetTotalActiveBalance.expectedTotalActiveBalance
  rw [show (childArgs a t).toBalance = BalanceCall.redirect a.toBalance t from rfl,
    BalanceCall.redirected_sum,← eq.limits.base.total,eq.div]
  rfl

theorem SameConsolidation.earlyRate (eq : SameConsolidation m n a) (t : Nat) :
    GetConsolidationChurnLimit.difference n (childArgs a t) =
    GetConsolidationChurnLimit.difference m a.toLimit := by
  unfold GetConsolidationChurnLimit.difference ActivationChurn.limit childArgs
  rw [eq.limits.rounded,eq.cap]
  rfl

theorem SameConsolidation.rateEq (eq : SameConsolidation m n a) :
    rate .consolidation m a = rate .consolidation n a := by
  simp only [rate]
  split
  · exact (eq.lateRate a.out).symm
  · exact (eq.earlyRate a.out).symm

theorem SameConsolidation.inputEq (eq : SameConsolidation m n a) :
    input .consolidation m a = input .consolidation n a := by
  unfold input current
  rw [eq.limits.base.epoch,eq.rateEq,eq.earliest,eq.left,eq.amount]


theorem SameConsolidation.returned (eq : SameConsolidation m n a) {code : Nat}
    (e : GetConsolidationChurnLimit.Entry n (childArgs a tmp))
    (ret : GetConsolidationChurnLimit.result n (childArgs a tmp) code b) :
    code = BalanceCall.status m a.toBalance ∧ (code = Status.OK → HoldsU64 b tmp (rate .consolidation m a)) := by
  rw [← eq.status tmp]
  unfold BalanceCall.status
  unfold GetConsolidationChurnLimit.result at ret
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
      obtain ⟨st,x,hx,val⟩ := ret
      refine ⟨st,fun _ => ?_⟩
      unfold GetConsolidationChurnLimit.Entry at e
      rw [show (childArgs a tmp).fork = a.fork from rfl] at e
      simp only [rate]
      split
      next g =>
        rw [ite_eq_left g] at e
        obtain ⟨v,hv,rate⟩ := GetConsolidationChurnLimit.refOk e (Nat.lt_of_not_ge safe)
        rw [hv] at hx
        cases hx
        rw [rate,eq.lateRate] at val
        exact val
      next g =>
        rw [ite_eq_right g] at e
        obtain ⟨v,hv,rate⟩ := GetConsolidationChurnLimit.earlierOk (m:=n) (a:=childArgs a tmp) g e (Nat.lt_of_not_ge safe)
        rw [hv] at hx
        cases hx
        rw [rate,eq.earlyRate] at val
        exact val

end Lantern.Proofs.ChurnUpdate

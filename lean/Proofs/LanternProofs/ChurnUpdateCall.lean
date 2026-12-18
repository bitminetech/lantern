import LanternProofs.ChurnUpdateInputs
import LanternReference.AppendPendingDeposit
namespace Lantern.Proofs.ChurnUpdate

open Lantern.Reference Lantern.Reference.ChurnUpdate Lantern.Models
open ChurnQueue (Input)

variable {k : Kind} {m n b : Memory} {a : Args} {q : Address} {tmp : Nat}


set_option maxHeartbeats 800000

def childArgs (a : Args) (tmp : Nat) := ActivationCall.redirect a.toLimit tmp

structure SameExit (m n : Memory) (a : Args) : Prop where
  limits : ActivationCall.Inputs (limitKind a) m n a.toLimit
  cap : ActivationChurn.cap .balance m a.toLimit = ActivationChurn.cap .balance n a.toLimit
  amount : u64At m a.amount = u64At n a.amount
  earliest : u64At m (queue .exit a + 8) = u64At n (queue .exit a + 8)
  left : u64At m (queue .exit a) = u64At n (queue .exit a)

theorem copy64 {p : Nat} (h : Fits p 8) (eq : ∀ q, Within p 8 q → m q = n q) :
    u64At m p = u64At n p := by
  apply AppendPendingDeposit.readCongr
  intro j hj
  apply eq
  unfold Within addr
  unfold Fits at h
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

theorem sameExit (e : Entry .exit m a) (agree : ∀ q, readable a q → m q = n q) :
    SameExit m n a := by
  have fq := queueFit e
  have fc : Fits a.config 1928 := cfgFit e
  unfold Fits at fq fc
  refine ⟨ActivationCall.inputs (childExit e) (fun p h => agree p (exitRead e (.inl h))),
    copy64 (p := a.config+184) (by unfold Fits;omega) (fun p h => agree p (cfgRead (by decide) h)),
    copy64 e.amountFit (fun p h => agree p (.inr (.inr (.inr h)))),?_,?_⟩
  · apply copy64 (by unfold Fits;omega)
    intro p hp
    exact agree p (.inl (queueIn e (by unfold Within at hp ⊢;omega)))
  · apply copy64 (by unfold Fits;omega)
    intro p hp
    exact agree p (.inl (queueIn e (by unfold Within at hp ⊢;omega)))

theorem SameExit.enter (eq : SameExit m n a) (e : Entry .exit m a)
    (slot : ActivationCall.Slot a.toLimit tmp) :
    BalanceChurn.Entry (limitKind a) n (childArgs a tmp) :=
  eq.limits.enter (childExit e) slot

theorem SameExit.status (eq : SameExit m n a) (t : Nat) :
    BalanceCall.status n (childArgs a t).toBalance = BalanceCall.status m a.toBalance := by
  rw [eq.limits.base.status_eq]
  unfold BalanceCall.status
  rw [show (childArgs a t).toBalance = BalanceCall.redirect a.toBalance t from rfl,
    BalanceCall.redirected_sum]
  rfl

theorem SameExit.rateEq (eq : SameExit m n a) :
    rate .exit m a = rate .exit n a := by
  have rr := eq.limits.rounded a.out
  change BalanceChurn.rounded (limitKind a) n a.toLimit =
    BalanceChurn.rounded (limitKind a) m a.toLimit at rr
  unfold rate
  unfold limitKind at rr
  by_cases g : a.fork = Fork.gloas
  · simp only [ite_eq_left g] at rr ⊢
    exact rr.symm
  · simp only [ite_eq_right g,ActivationChurn.limit] at rr ⊢
    rw [eq.cap,rr]

theorem SameExit.inputEq (eq : SameExit m n a) :
    input .exit m a = input .exit n a := by
  unfold input current
  rw [eq.limits.base.epoch,eq.rateEq,eq.earliest,eq.left,eq.amount]

set_option linter.constructorNameAsVariable false in
theorem SameExit.late (eq : SameExit m n a) (g : a.fork = Fork.gloas)
    {code : Nat} (e : BalanceChurn.Entry .exit n (childArgs a tmp))
    (ret : BalanceChurn.result .exit n (childArgs a tmp) code b) :
    code = BalanceCall.status m a.toBalance ∧ (code = Status.OK → HoldsU64 b tmp (rate .exit m a)) := by
  have inp := eq.limits
  simp only [rate,ite_eq_left g,limitKind] at inp ⊢
  exact inp.returned (f := b) (tmp := tmp) (code := code) e ret

set_option linter.constructorNameAsVariable false in
theorem SameExit.early (eq : SameExit m n a) (g : a.fork ≠ Fork.gloas)
    {code : Nat} (e : BalanceChurn.Entry .balance n (childArgs a tmp))
    (ret : ActivationChurn.result .balance n (childArgs a tmp) code b) :
    code = BalanceCall.status m a.toBalance ∧ (code = Status.OK → HoldsU64 b tmp (rate .exit m a)) := by
  have inp := eq.limits
  simp only [rate,ite_eq_right g,limitKind] at inp ⊢
  rw [← eq.status tmp]
  unfold BalanceCall.status
  unfold ActivationChurn.result at ret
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
    next good =>
      rw [ite_eq_right good]
      obtain ⟨st,x,hx,val⟩ := ret
      obtain ⟨y,hy,rateY⟩ := ActivationChurn.refOk e (Nat.lt_of_not_ge good)
      rw [hy] at hx
      cases hx
      rw [rateY,ActivationChurn.limit,childArgs,inp.rounded] at val
      change HoldsU64 b tmp (min (ActivationChurn.cap .balance n a.toLimit) _) at val
      rw [← eq.cap] at val
      exact ⟨st,fun _ => val⟩

end Lantern.Proofs.ChurnUpdate

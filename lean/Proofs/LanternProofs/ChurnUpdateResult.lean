import LanternProofs.ChurnUpdateCall

namespace Lantern.Proofs.ChurnUpdate
open Lantern.Reference Lantern.Reference.ChurnUpdate Lantern.Models
open GetTotalActiveBalance (scratchSize requiredScratchSize)
variable {k : Kind} {m b : Memory} {a : Args} {epoch left : Nat}

def small (m : Memory) (a : Args) :=
  scratchSize m a.toBalance < requiredScratchSize m a.toBalance

theorem isSmall : BalanceCall.status m a.toBalance = Status.BUFFER_TOO_SMALL ↔ small m a := by
  unfold BalanceCall.status small
  split
  · exact iff_of_true rfl ‹_›
  next n =>
    apply iff_of_false _ n
    split <;> decide

theorem isOk : BalanceCall.status m a.toBalance = Status.OK ↔ ¬small m a ∧ safe m a := by
  unfold BalanceCall.status small safe
  split
  next h => exact iff_of_false (by decide) (fun hn => hn.1 h)
  next hn =>
    split
    next ov => exact iff_of_false (by decide) (fun h => Nat.not_lt_of_ge ov h.2)
    next ok => exact iff_of_true rfl ⟨hn,Nat.lt_of_not_ge ok⟩

theorem shortResult (k : Kind) (st : BalanceCall.status m a.toBalance = Status.BUFFER_TOO_SMALL)
    (same' : ∀ q, argumentByte a q → b q = m q) :
    result k m a Status.BUFFER_TOO_SMALL b := by
  have yes := isSmall.mp st
  unfold small at yes
  rw [result,ite_eq_left yes]
  exact ⟨rfl,fun q h => same' q (.inl (.inl (.inr (.inr h)))),
    fun q h => same' q (.inr (.inr h)),fun q h => same' q (.inl (.inl (.inl h)))⟩

def rejected (m : Memory) (a : Args) (b : Memory) :=
  HoldsU64 b a.verdict Status.INVALID_OVERFLOW ∧ same m b a.state a.stateBytes ∧ same m b a.out 8

theorem invalidResult (k : Kind) (st : BalanceCall.status m a.toBalance ≠ Status.BUFFER_TOO_SMALL)
    (bad : BalanceCall.status m a.toBalance ≠ Status.OK) (r : rejected m a b) :
    result k m a Status.OK b := by
  have ns := mt isSmall.mpr st
  have ov : ¬safe m a := fun h => bad (isOk.mpr ⟨ns,h⟩)
  unfold small at ns
  rw [result,ite_eq_right ns,overflow k ov]
  exact ⟨rfl,r⟩

theorem errorResult {err : EthLib.Base.ArithError} (e : Entry k m a)
    (st : BalanceCall.status m a.toBalance = Status.OK)
    (bad : (input k m a).evaluate = .error err) (r : rejected m a b) :
    result k m a Status.OK b := by
  have ok := isOk.mp st
  have eq := agreement e ok.2
  rw [bad] at eq
  unfold small at ok
  rw [result,ite_eq_right ok.1]
  refine ⟨rfl,?_⟩
  cases hr : reference k m a with
  | error => exact r
  | ok v => rw [hr] at eq; cases eq

def accepted (k : Kind) (a : Args) (b : Memory) (epoch left : Nat) :=
  HoldsU64 b a.verdict 0 ∧ HoldsU64 b a.out epoch ∧ HoldsU64 b (queue k a) left ∧
    HoldsU64 b (queue k a + 8) epoch

theorem successResult (e : Entry k m a)
    (st : BalanceCall.status m a.toBalance = Status.OK)
    (good : (input k m a).evaluate = .ok (epoch,left)) (r : accepted k a b epoch left) :
    result k m a Status.OK b := by
  have ok := isOk.mp st
  have eq := agreement e ok.2
  rw [good] at eq
  unfold small at ok
  rw [result,ite_eq_right ok.1]
  refine ⟨rfl,?_⟩
  cases hr : reference k m a with
  | error => rw [hr] at eq;cases eq
  | ok v =>
    rcases v with ⟨x,y⟩
    rw [hr] at eq
    change Except.ok (x.toNat,y.toNat) = (Except.ok (epoch,left) : Except EthLib.Consensus.AccessorError _) at eq
    cases eq
    exact r

end Lantern.Proofs.ChurnUpdate

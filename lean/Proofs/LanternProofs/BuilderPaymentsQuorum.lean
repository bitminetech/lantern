import LanternReference.ProcessBuilderPendingPayments

namespace Lantern.Proofs.ProcessBuilderPendingPayments

open Lantern.Models Lantern.Contract
open Lantern.Reference Lantern.Reference.ProcessBuilderPendingPayments
open EthLib.Consensus (BuilderPendingPayment BuilderPendingWithdrawal processBuilderPendingPayments
  getBuilderPaymentQuorumThreshold shiftPayments releasedPayments)

set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {m b c : Memory} {a : Args} {p n i j k : Nat}


theorem slotsEq (a : Args) :
    (GetTotalActiveBalance.toEthLibPreset a.preset).SLOTS_PER_EPOCH.toNat = slots a := by
  unfold slots
  cases a.preset <;> rfl

theorem slotBounds (a : Args) : slots a = 8 ∨ slots a = 32 := by
  unfold slots
  cases a.preset <;> decide

open GetTotalActiveBalance (sumActiveBalances sumActiveBalancesRem validatorEffectiveBalance
  validatorExitEpoch validatorActivationEpoch currentEpoch isActiveAt validatorsCount validatorAddr)

theorem currentEq (he : Entry m a) : currentEpoch m (balance a) = current a := by
  change ComputeEpochAtSlot.ref a.preset (u64At m (a.state+48)) = _
  rw [he.slot,ComputeEpochAtSlot.ref_eq_div _ _ a.slot.toNat_lt]
  unfold current slots
  cases a.preset <;> rfl

theorem validatorEq (he : Entry m a) (i : Nat) :
    validatorAddr m (balance a) i = record a i := by
  change a.state + u64At m (field a) + 128*i = _
  rw [he.offset]
  rfl

theorem sumEq (he : Entry m a) (le : i+n ≤ a.validators) :
    sumActiveBalancesRem m (balance a) n i = sum a n i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    have hi : i < a.validators := by omega
    have act : validatorActivationEpoch m (balance a) i = (a.activation i).toNat := by
      change u64At m (validatorAddr m (balance a) i+104) = _
      rw [validatorEq he,he.activation i hi]
    have ex : validatorExitEpoch m (balance a) i = (a.exitEpoch i).toNat := by
      change u64At m (validatorAddr m (balance a) i+112) = _
      rw [validatorEq he,he.exitEpoch i hi]
    have eff : validatorEffectiveBalance m (balance a) i = (a.effective i).toNat := by
      change u64At m (validatorAddr m (balance a) i+80) = _
      rw [validatorEq he,he.effective i hi]
    rw [sumActiveBalancesRem,sum,ih (by omega)]
    simp only [isActiveAt,act,ex,eff,currentEq he,decide_eq_true_eq,term,active]

theorem totalEq (he : Entry m a) : sumActiveBalances m (balance a) = total a := by
  have count : validatorsCount m (balance a) = a.validators := by
    change u64At m (a.state+(GetTotalActiveBalance.validatorsOffset a.preset+8)) = _
    rw [← Nat.add_assoc]
    exact he.countValidators
  rw [sumActiveBalances,count]
  exact sumEq he (by omega)

theorem qRef (m : Memory) (a : Args) :
    getBuilderPaymentQuorumThreshold (initial m a) = BuilderPaymentQuorum.ref m (balance a) := by
  unfold BuilderPaymentQuorum.ref
  rfl

theorem qOverflow (he : Entry m a) (ov : 2^64 ≤ total a) :
    ref m a = .error (.balanceOverflow (total a)) := by
  have e := BuilderPaymentQuorum.refOverflow m (balance a) (by rw [totalEq he];exact ov)
  rw [totalEq he] at e
  simp only [ref,processBuilderPendingPayments,qRef,e,Bind.bind,Except.bind]

theorem qOk (he : Entry m a) (ok : total a < 2^64) :
    ∃ v, getBuilderPaymentQuorumThreshold (initial m a) = .ok v ∧ v.toNat = quorum a := by
  obtain ⟨v,h,val⟩ := BuilderPaymentQuorum.refOk (m:=m) (a:=balance a) (by rw [totalEq he];exact ok)
  rw [GetTotalActiveBalance.expectedTotalActiveBalance,totalEq he] at val
  exact ⟨v,(qRef m a).trans h,val⟩

end Lantern.Proofs.ProcessBuilderPendingPayments

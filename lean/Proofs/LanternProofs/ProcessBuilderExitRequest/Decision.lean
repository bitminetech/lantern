import LanternProofs.ProcessBuilderExitRequest.Agreement

namespace Lantern.Proofs.ProcessBuilderExitRequest
open Lantern.Models Lantern.Contract
open Lantern.Reference Lantern.Reference.ProcessBuilderExitRequest
open EthLib.Consensus (Builder BuilderPendingWithdrawal BuilderPendingPayment findBuilderByPubkey
  processBuilderExitRequest getBuilder isActiveBuilder getCurrentEpoch getPendingBalanceToWithdrawForBuilder
  initiateBuilderExit pendingBuilderTotal owedBy liftAccessor liftArith FAR_FUTURE_EPOCH)
open EthLib.Base
set_option maxRecDepth 16000
set_option maxHeartbeats 3200000
set_option linter.unusedSimpArgs false
variable {m b c : Memory} {a : Args} {i j k p q n acc : Nat}

theorem chosen (he : Entry m a) (hi : i < a.size) (h : NoEarlier a i) (ok : keyMatch a i) :
    Agreement a (decision a i) := by
  have idx : i < (registry a).size := by rwa [sizeReg]
  have small : i < 2^64 := Nat.lt_trans hi (he.size ▸ InitiateBuilderExit.u64At_lt m _)
  let u := UInt64.ofNatLT i small
  have atIndex : getBuilder (initial a) (by decide) u = .ok (a.builder i) := by
    unfold getBuilder
    change (match (registry a)[i]? with
      | some b => Except.ok b
      | none => Except.error (EthLib.Consensus.AccessorError.builderIndexOutOfRange u)) = _
    rw [Array.getElem?_eq_getElem idx,readReg]
  have checked : Uint64.ofNatChecked i = .ok u := by
    unfold Uint64.ofNatChecked Uint64.ofNat?
    rw [dite_eq_left small]
  have choose := found idx h ok
  have active : isActiveBuilder (initial a) (by decide) u = .ok
      (decide ((a.builder i).depositEpoch.toNat < a.finalized.toNat) &&
        decide ((a.builder i).withdrawableEpoch = FAR_FUTURE_EPOCH)) := by
    rw [isActiveBuilder,atIndex]
    change Except.ok (ε:=EthLib.Consensus.AccessorError)
      (decide ((a.builder i).depositEpoch < a.finalized) &&
       ((a.builder i).withdrawableEpoch == FAR_FUTURE_EPOCH)) = _
    apply congrArg Except.ok
    apply Bool.eq_iff_iff.mpr
    simp [UInt64.lt_iff_toNat_lt]
  have lookup : pendingBuilderTotal (initial a) (by decide) u = total a i := totalEq _ _ small
  have owed : getPendingBalanceToWithdrawForBuilder (initial a) (by decide) u =
      if hh : total a i < 2^64 then .ok (UInt64.ofNatLT (total a i) hh)
      else .error (.balanceOverflow (total a i)) := by
    unfold getPendingBalanceToWithdrawForBuilder
    rw [lookup]
    by_cases st : total a i < 2^64
    · simp only [Uint64.ofNat?,dite_eq_left st];rfl
    · simp only [Uint64.ofNat?,dite_eq_right st];rfl
  have time : (getCurrentEpoch (initial a)).toNat + (config a).MIN_BUILDER_WITHDRAWABILITY_DELAY.toNat =
      deadline a := rfl
  have call : initiateBuilderExit (config a) (initial a) (by decide) u =
      if deadline a < 2^64 then .ok ((initial a).putBuilder (by decide) i idx
          { a.builder i with withdrawableEpoch := (deadline a).toUInt64 })
      else .error (.arith .overflow) := by
    rw [initiateBuilderExit,atIndex]
    change (do
      let w ← liftArith (Uint64.addChecked (getCurrentEpoch (initial a)) (config a).MIN_BUILDER_WITHDRAWABILITY_DELAY)
      (initial a).setBuilder (by decide) u { a.builder i with withdrawableEpoch := w }) = _
    rw [Uint64.addChecked,time]
    split
    · have add : getCurrentEpoch (initial a) + (config a).MIN_BUILDER_WITHDRAWABILITY_DELAY =
          (deadline a).toUInt64 := by
        apply UInt64.toNat_inj.mp
        rw [UInt64.toNat_add,time];rfl
      rw [add]
      change (initial a).setBuilder (by decide) u { a.builder i with withdrawableEpoch := (deadline a).toUInt64 } = _
      unfold EthLib.Consensus.BeaconState.setBuilder
      rw [dite_eq_left (show u.toNat < ((initial a).builders (by decide)).data.size from idx)]
      rfl
    · rfl
  unfold decision
  have reduce : ref a = (do
      unless ← liftAccessor (isActiveBuilder (initial a) (by decide) u) do return initial a
      unless (a.builder i).executionAddress = a.query.sourceAddress do return initial a
      unless (← liftAccessor (getPendingBalanceToWithdrawForBuilder (initial a) (by decide) u)) = 0 do
        return initial a
      liftAccessor (initiateBuilderExit (config a) (initial a) (by decide) u)) := by
    rw [ref,processBuilderExitRequest,choose]
    simp only [checked]
    simp only [Fin.getElem_fin,show ((initial a).builders (by decide)).data = registry a from rfl,readReg]
    rfl
  rw [active,owed,call] at reduce
  split
  · rename_i past
    rw [decide_eq_true past,Bool.true_and] at reduce
    split
    · rename_i far
      rw [decide_eq_true far] at reduce
      split
      · rename_i same
        simp only [liftAccessor,Except.mapError,bind,Except.bind,pure,Except.pure,ite_eq_left same,ite_true,
          Bool.false_eq_true,ite_false] at reduce
        split
        · rename_i smallTotal
          rw [dite_eq_left smallTotal] at reduce
          change ref a = (if UInt64.ofNatLT (total a i) smallTotal = 0 then liftAccessor (if deadline a < 2^64 then .ok ((initial a).putBuilder (by decide) i idx { a.builder i with withdrawableEpoch := (deadline a).toUInt64 }) else .error (.arith .overflow)) else .ok (initial a)) at reduce
          split
          · rename_i zero
            have z : UInt64.ofNatLT (total a i) smallTotal = 0 := UInt64.toNat_inj.mp zero
            rw [z] at reduce
            split
            · rename_i onTime
              rw [ite_eq_left onTime] at reduce
              exact ⟨idx,reduce⟩
            · rename_i overflow
              rw [ite_eq_right overflow] at reduce
              exact Or.inr reduce
          · rename_i nonzero
            have z : UInt64.ofNatLT (total a i) smallTotal ≠ 0 := fun e => nonzero (congrArg UInt64.toNat e)
            simp only [z,ite_false] at reduce
            exact reduce
        · rename_i overflow
          rw [dite_eq_right overflow] at reduce
          exact Or.inl ⟨_,reduce⟩
      · rename_i different
        simp only [liftAccessor,Except.mapError,bind,Except.bind,pure,Except.pure,ite_eq_right different,ite_false,
          Bool.false_eq_true] at reduce
        exact reduce
    · rename_i started
      rw [decide_eq_false started] at reduce
      exact reduce
  · rename_i future
    rw [decide_eq_false future,Bool.false_and] at reduce
    exact reduce

end Lantern.Proofs.ProcessBuilderExitRequest

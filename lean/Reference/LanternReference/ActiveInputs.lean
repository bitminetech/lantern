import LanternReference.GetTotalActiveBalance

namespace Lantern.Reference.BalanceCall

open Lantern.Contract Lantern.Models GetTotalActiveBalance

/-- Relocate the caller's result pointer into a private stack slot. -/
def redirect (a : Args) (tmp : Nat) : Args := { a with out := tmp }

structure Slot (a : Args) (tmp : Nat) : Prop where
  align : tmp % 8 = 0
  fits : Fits tmp 8
  state : Apart tmp 8 a.state a.stateBytes
  scratch : Apart tmp 8 a.scratch a.scratchBytes

structure Inputs (m₁ m₂ : Memory) (a : Args) : Prop where
  size : u64At m₁ a.state = u64At m₂ a.state
  balances : balancesPartOffset m₁ a = balancesPartOffset m₂ a
  scratch : scratchSize m₁ a = scratchSize m₂ a
  count : validatorsCount m₁ a = validatorsCount m₂ a
  offset : validatorsPartOffset m₁ a = validatorsPartOffset m₂ a
  required : requiredScratchSize m₁ a = requiredScratchSize m₂ a
  epoch : currentEpoch m₁ a = currentEpoch m₂ a
  activation : ∀ i, i < validatorsCount m₁ a →
    validatorActivationEpoch m₁ a i = validatorActivationEpoch m₂ a i
  exitEpoch : ∀ i, i < validatorsCount m₁ a →
    validatorExitEpoch m₁ a i = validatorExitEpoch m₂ a i
  active : ∀ i, i < validatorsCount m₁ a → isActiveAt m₁ a i = isActiveAt m₂ a i
  effective : ∀ i, i < validatorsCount m₁ a →
    validatorEffectiveBalance m₁ a i = validatorEffectiveBalance m₂ a i
  visits : checkedVisits m₁ a 0 0 (validatorsCount m₁ a) = checkedVisits m₂ a 0 0 (validatorsCount m₂ a)
  total : sumActiveBalances m₁ a = sumActiveBalances m₂ a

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

private theorem getCurrentEpoch_ref_eq_of_within (p : Preset) (m1 m2 : Lantern.Reference.Memory) (state : Nat)
    (hfit : Fits state (GetCurrentEpoch.beaconStateMinBytes p))
    (h : ∀ q : Lantern.Reference.Address, Within state (GetCurrentEpoch.beaconStateMinBytes p) q → m1 q = m2 q) :
    GetCurrentEpoch.ref p m1 state = GetCurrentEpoch.ref p m2 state := by
  unfold GetCurrentEpoch.ref GetCurrentEpoch.stateAt EthLib.Consensus.getCurrentEpoch
    EthLib.Consensus.computeEpochAtSlot
  have h48 : 56 ≤ GetCurrentEpoch.beaconStateMinBytes p := by cases p <;> decide
  have hu : u64At m1 (state + GetCurrentEpoch.beaconStateSlotOffset) =
      u64At m2 (state + GetCurrentEpoch.beaconStateSlotOffset) := by
    change u64At m1 (state + 48) = u64At m2 (state + 48)
    unfold u64At
    exact readLE_eq_of_within m1 m2 (state + 48) 8 fun j hj => by
      apply h; unfold Fits at hfit; unfold Within
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : state + 48 + j < 2 ^ 64)]; omega
  rw [hu]

private theorem within_validator_field (m : Lantern.Reference.Memory) (a : Args)
    (hfit_part : Fits (a.state + validatorsPartOffset m a) (validatorMemBytes * validatorsCount m a))
    {idx : Nat} (hidx : idx < validatorsCount m a)
    {off : Nat} (hoff : off + 8 ≤ validatorMemBytes) (j : Nat) (hj : j < 8) :
    Within (a.state + validatorsPartOffset m a) (validatorMemBytes * validatorsCount m a)
      (addr (validatorAddr m a idx + off) + BitVec.ofNat 64 j) := by
  unfold Fits at hfit_part; unfold Within validatorAddr validatorAddrAt validatorsPartOffset validatorMemBytes at *
  have hv1 : 128 * idx + 128 ≤ 128 * validatorsCount m a := by
    have : idx + 1 ≤ validatorsCount m a := hidx
    calc 128 * idx + 128 = 128 * (idx + 1) := by omega
      _ ≤ 128 * validatorsCount m a := Nat.mul_le_mul_left _ this
  unfold addr
  rw [← BitVec.ofNat_add]
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega


set_option maxHeartbeats 650000 in
theorem inputs {m₁ m₂ : Memory} {a : Args} (ent₁ : entry m₁ a)
    (hagree : ∀ p, readable m₁ a p → m₁ p = m₂ p) : Inputs m₁ m₂ a := by
  have hst_agree : ∀ p, Within a.state (beaconStateMinBytes a.preset) p → m₁ p = m₂ p := fun p hp =>
    hagree p (Or.inl hp)
  have hscr_agree : ∀ p, Within a.scratch 8 p → m₁ p = m₂ p := fun p hp =>
    hagree p (Or.inr (Or.inr hp))
  have hst_fit : Fits a.state (beaconStateMinBytes a.preset) := ent₁.2.1
  have hscr_fit : Fits a.scratch 8 := by
    have := ent₁.2.2.2.2.2.1.2.1; have := ent₁.2.2.2.2.2.1.2.2; unfold Fits at *; omega
  have hscr_eq : scratchSize m₁ a = scratchSize m₂ a := by
    unfold scratchSize u64At; exact readLE_eq_of_within m₁ m₂ a.scratch 8 (fun j hj => hscr_agree _ (by
      unfold Within; unfold Fits at hscr_fit; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))
  have hvc_eq : validatorsCount m₁ a = validatorsCount m₂ a := by
    unfold validatorsCount validatorsCountAt u64At; exact readLE_eq_of_within m₁ m₂ (a.state + validatorsCountOffset a.preset) 8 (fun j hj =>
      hst_agree _ (by
        unfold Within; unfold Fits at hst_fit
        cases hpr : a.preset <;>
          simp only [hpr, validatorsCountOffset, validatorsOffset, beaconStateMinBytes, BitVec.toNat_ofNat] at hst_fit ⊢ <;>
          rw [Nat.mod_eq_of_lt (by omega)] <;> omega))
  have hvo_eq : validatorsPartOffset m₁ a = validatorsPartOffset m₂ a := by
    unfold validatorsPartOffset validatorsPartOffsetAt u64At; exact readLE_eq_of_within m₁ m₂ (a.state + validatorsOffset a.preset) 8 (fun j hj =>
      hst_agree _ (by
        unfold Within; unfold Fits at hst_fit
        cases hpr : a.preset <;>
          simp only [hpr, validatorsOffset, beaconStateMinBytes, BitVec.toNat_ofNat] at hst_fit ⊢ <;>
          rw [Nat.mod_eq_of_lt (by omega)] <;> omega))
  have hreq_eq : requiredScratchSize m₁ a = requiredScratchSize m₂ a := by
    unfold requiredScratchSize; rw [hvc_eq]
  have hfit_part : Fits (a.state + validatorsPartOffset m₁ a) (validatorMemBytes * validatorsCount m₁ a) :=
    ent₁.2.2.2.2.1
  have hce_eq : currentEpoch m₁ a = currentEpoch m₂ a := by
    rw [currentEpoch_eq_getCurrentEpoch, currentEpoch_eq_getCurrentEpoch]
    exact getCurrentEpoch_ref_eq_of_within a.preset m₁ m₂ a.state hst_fit hst_agree
  have hval_eq : ∀ i, i < validatorsCount m₁ a → ∀ off, off + 8 ≤ validatorMemBytes →
      u64At m₁ (validatorAddr m₁ a i + off) = u64At m₂ (validatorAddr m₂ a i + off) := by
    intro i hi off hoff
    have hvAddr : validatorAddr m₁ a i = validatorAddr m₂ a i := by
      unfold validatorAddr validatorAddrAt
      rw [show validatorsPartOffsetAt a.preset m₁ a.state =
        validatorsPartOffsetAt a.preset m₂ a.state from hvo_eq]
    rw [← hvAddr]
    unfold u64At
    apply readLE_eq_of_within
    intro j hj
    apply hagree _ _
    refine Or.inr (Or.inl ?_)
    rw [BitVec.ofNat_add]
    exact within_validator_field m₁ a hfit_part hi hoff j hj
  have hactive : ∀ i, i < validatorsCount m₁ a → isActiveAt m₁ a i = isActiveAt m₂ a i := by
    intro i hi
    change decide (validatorActivationEpoch m₁ a i ≤ currentEpoch m₁ a ∧
        currentEpoch m₁ a < validatorExitEpoch m₁ a i) =
      decide (validatorActivationEpoch m₂ a i ≤ currentEpoch m₂ a ∧
        currentEpoch m₂ a < validatorExitEpoch m₂ a i)
    change decide (u64At m₁ (validatorAddr m₁ a i + validatorActivationEpochOffset) ≤ currentEpoch m₁ a ∧
        currentEpoch m₁ a < u64At m₁ (validatorAddr m₁ a i + validatorExitEpochOffset)) =
      decide (u64At m₂ (validatorAddr m₂ a i + validatorActivationEpochOffset) ≤ currentEpoch m₂ a ∧
        currentEpoch m₂ a < u64At m₂ (validatorAddr m₂ a i + validatorExitEpochOffset))
    rw [hce_eq, hval_eq i hi validatorActivationEpochOffset (by decide),
      hval_eq i hi validatorExitEpochOffset (by decide)]
  have heffective : ∀ i, i < validatorsCount m₁ a →
      validatorEffectiveBalance m₁ a i = validatorEffectiveBalance m₂ a i := by
    intro i hi
    exact hval_eq i hi validatorEffectiveBalanceOffset (by decide)
  have hv_eq : checkedVisits m₁ a 0 0 (validatorsCount m₁ a) =
      checkedVisits m₂ a 0 0 (validatorsCount m₂ a) := by
    rw [← hvc_eq]
    exact checkedVisits_congr m₁ m₂ a 0 0 _ (fun i _ hi => hactive i (by omega))
      (fun i _ hi => heffective i (by omega))
  have ho_eq : sumActiveBalances m₁ a = sumActiveBalances m₂ a := by
    unfold sumActiveBalances
    rw [← hvc_eq]
    have aux : ∀ rem idx, idx + rem ≤ validatorsCount m₁ a →
        sumActiveBalancesRem m₁ a rem idx = sumActiveBalancesRem m₂ a rem idx := by
      intro rem
      induction rem with
      | zero => intro _ _; rfl
      | succ rem ih =>
        intro idx hb
        rw [sumActiveBalancesRem, sumActiveBalancesRem, hactive idx (by omega), heffective idx (by omega),
          ih (idx + 1) (by omega)]
    rw [aux _ 0 (by omega)]
  refine ⟨?_, ?_, hscr_eq, hvc_eq, hvo_eq, hreq_eq, hce_eq,
    fun i hi => hval_eq i hi validatorActivationEpochOffset (by decide),
    fun i hi => hval_eq i hi validatorExitEpochOffset (by decide), hactive, heffective, hv_eq, ho_eq⟩
  · apply readLE_eq_of_within
    intro j hj
    apply hst_agree
    have : 8 ≤ beaconStateMinBytes a.preset := by cases a.preset <;> decide
    unfold Within
    unfold Fits at hst_fit
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  · unfold balancesPartOffset u64At
    apply readLE_eq_of_within
    intro j hj
    apply hst_agree
    have : validatorsOffset a.preset + 24 ≤ beaconStateMinBytes a.preset := by cases a.preset <;> decide
    unfold Within
    unfold Fits at hst_fit
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega

theorem Inputs.readable_iff {m n : Memory} {a : Args} (h : Inputs m n a) (tmp : Nat) (p : Address) :
    readable n (redirect a tmp) p ↔ readable m a p := by
  change readable n a p ↔ _
  unfold readable
  rw [h.offset, h.count]

theorem Inputs.enter {m n : Memory} {a : Args} {tmp : Nat} (h : Inputs m n a)
    (ent : entry m a) (slot : Slot a tmp) : entry n (redirect a tmp) := by
  rcases ent with ⟨sa, sf, vo, va, vf, scr, _, _, _, _, _, ss, sv, lay⟩
  rcases lay with ⟨size, fits, lb, cap, endV, ba, bs, sz, _, disj, _⟩
  have min : beaconStateMinBytes a.preset ≤ a.stateBytes := by omega
  have vend : validatorsPartOffset m a + validatorMemBytes * validatorsCount m a ≤ a.stateBytes :=
    Nat.le_trans endV bs
  have sep := slot.state
  have ds := slot.scratch
  unfold Apart at sep ds
  change a.scratch % 8 = 0 ∧ 8 ≤ scratchSize m a ∧ Fits a.scratch (scratchSize m a) at scr
  unfold entry layout
  simp only [redirect, validatorsPartOffset, validatorsCount, balancesPartOffset, scratchSize,
    ScratchBuffer]
  unfold validatorsPartOffset validatorsCount balancesPartOffset scratchSize at *
  have eqs := h.scratch
  have eqo := h.offset
  have eqc := h.count
  have eqb := h.balances
  unfold validatorsPartOffset at eqo
  unfold validatorsCount at eqc
  unfold balancesPartOffset at eqb
  unfold scratchSize at eqs
  rw [← eqo, ← eqc, ← eqs, ← eqb, ← h.size]
  exact ⟨sa, sf, vo, va, vf, scr, slot.align, slot.fits, by unfold Apart; omega,
    by unfold Apart; omega, by unfold Apart; omega, ss, sv, size, fits, lb, cap, endV,
    ba, bs, sz, slot.state, disj, slot.scratch⟩


def status (m : Memory) (a : Args) :=
  if scratchSize m a < requiredScratchSize m a then Status.BUFFER_TOO_SMALL
  else if 2^64 ≤ sumActiveBalances m a then Status.INVALID_OVERFLOW else Status.OK

theorem Inputs.status_eq {m n : Memory} {a : Args} (h : Inputs m n a) :
    status m a = status n a := by
  unfold status
  rw [h.scratch, h.required, h.total]

theorem redirected_sum (m : Memory) (a : Args) (tmp : Nat) :
    sumActiveBalances m (redirect a tmp) = sumActiveBalances m a := by
  have aux : ∀ rem idx, sumActiveBalancesRem m (redirect a tmp) rem idx =
      sumActiveBalancesRem m a rem idx := by
    intro rem
    induction rem with
    | zero => intro _; rfl
    | succ rem ih =>
      intro idx
      rw [sumActiveBalancesRem, sumActiveBalancesRem, ih]
      rfl
  exact aux _ 0

set_option maxHeartbeats 500000 in
set_option linter.constructorNameAsVariable false in
theorem Inputs.returned {m n f : Memory} {a : Args} {tmp code : Nat} (h : Inputs m n a)
    (ret : result n (redirect a tmp) code f) :
    code = status m a ∧ (code = Status.OK → HoldsU64 f tmp (expectedTotalActiveBalance m a)) := by
  let b := redirect a tmp
  have ss : scratchSize n b = scratchSize m a := h.scratch.symm
  have req : requiredScratchSize n b = requiredScratchSize m a := h.required.symm
  have sum : sumActiveBalances n b = sumActiveBalances m a := (redirected_sum n a tmp).trans h.total.symm
  change result n b code f at ret
  unfold status
  split
  next small =>
    rw [result_tooSmall (by rw [ss,req]; exact small)] at ret
    have hh := ret
    exact ⟨hh.1, fun ok => False.elim ((by decide : Status.BUFFER_TOO_SMALL ≠ Status.OK)
      (hh.1.symm.trans ok))⟩
  next large =>
    have hcap : requiredScratchSize n b ≤ scratchSize n b := by rw [ss,req]; omega
    split
    next ov =>
      rw [result_overflow hcap (by rw [sum]; exact ov)] at ret
      have hh := ret
      exact ⟨hh.1, fun ok => False.elim ((by decide : Status.INVALID_OVERFLOW ≠ Status.OK)
        (hh.1.symm.trans ok))⟩
    next safe =>
      have no : sumActiveBalances n b < 2^64 := by rw [sum]; omega
      rw [result_ok hcap no] at ret
      obtain ⟨st,v,ev,hv⟩ := ret
      rw [ethLibTotalActiveBalance_eq_getTotalActiveBalance n b no] at ev
      cases ev
      rw [UInt64.toNat_ofNat_of_lt' (expectedTotalActiveBalance_lt n b no)] at hv
      unfold expectedTotalActiveBalance at hv
      rw [sum] at hv
      exact ⟨st, fun _ => hv⟩

end Lantern.Reference.BalanceCall

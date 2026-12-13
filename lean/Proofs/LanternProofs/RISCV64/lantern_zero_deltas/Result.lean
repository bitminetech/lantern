import LanternProofs.RISCV64.lantern_zero_deltas.Success

namespace Lantern.Proofs.RISCV64.lantern_zero_deltas

open LeanRV64D LeanRV64D.Functions
open Lantern.Reference Lantern.Reference.ZeroDeltas Lantern.Models.RISCV64
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

noncomputable section

set_option maxHeartbeats 1800000
set_option maxRecDepth 100000
attribute [local irreducible] count

theorem successfulStatus (m : Lantern.Reference.Memory) (a : Args)
    (hn : count m a ≤ validatorLimit) (hc : sufficient m a) : expectedStatus m a = Status.OK := by
  unfold sufficient at hc
  simp only [expectedStatus, ite_eq_right (Nat.not_lt.mpr hn), ite_eq_right (Nat.not_lt.mpr hc)]

theorem publishedHeaders {e m a c hi lo} (h : Ctx e m a c hi lo) (hc : sufficient m a) :
    listOffset (publishCount e m a) a.list = 24 ∧ listCount (publishCount e m a) a.list = count m a := by
  have h₈ := fitsWord h.entry hc (off := 8) (by decide)
  have h₁₆ := fitsWord h.entry hc (off := 16) (by decide)
  change u64At (publishCount e m a) (a.list + 8) = 24 ∧
    u64At (publishCount e m a) (a.list + 16) = count m a
  constructor
  · have he : u64At (publishCount e m a) (a.list + 8) = u64At (publishOffset e a) (a.list + 8) := by
      apply AllZero.readLE_agree
      intro i hi'
      have hr : ¬Within (a.list + 16) 8 (addr (a.list + 8 + i)) := by
        have hf := h₁₆
        unfold Fits at hf
        unfold Within
        rw [show (addr (a.list + 8 + i)).toNat = a.list + 8 + i from Nat.mod_eq_of_lt (by omega)]
        omega
      exact store64Mem_outside _ _ _ h₁₆ _ hr
    rw [he]
    exact u64At_store64Mem _ _ _ h₈
  · have hcount := u64At_store64Mem (publishOffset e a) (a.list + 16) (addr (count m a)) h₁₆
    exact hcount.trans (Nat.mod_eq_of_lt (u64Count m a))

theorem stagedOutside {e m a c hi lo} (h : Ctx e m a c hi lo) (p : Address) (hs : ¬stack e p) :
    stagedMem e m a p = publishCount e m a p := by
  have hf : addr (frame e).toNat = frame e := by simp only [addr, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  change store64Mem (publishCount e m a) (frame e) (addr (8 * count m a)) p = _
  rw [← hf]
  apply store64Mem_outside _ _ _ (leafLenFit h) p
  intro hp
  change Within (frame e).toNat 8 p at hp
  exact hs (frameSpan h (by unfold Within at *; omega))

theorem publishedOutside {e m a c hi lo} (h : Ctx e m a c hi lo) (hc : sufficient m a)
    (p : Address) (hs : ¬stack e p) (hp : ¬initialized m a p) :
    publishCount e m a p = m p := by
  have h₈ : ¬Within (a.list + 8) 8 p := by
    intro h'
    apply hp
    unfold initialized Within at *
    omega
  have h₁₆ : ¬Within (a.list + 16) 8 p := by
    intro h'
    apply hp
    unfold initialized Within at *
    omega
  unfold publishCount publishOffset
  rw [store64Mem_outside _ _ _ (fitsWord h.entry hc (off := 16) (by decide)) _ h₁₆,
    store64Mem_outside _ _ _ (fitsWord h.entry hc (off := 8) (by decide)) _ h₈]
  exact savedOutside h p hs

theorem successUntouched {e m a c hi lo} (h : Ctx e m a c hi lo) (hc : sufficient m a) {s : CPU}
    (st : SuccessState e m a c hi lo s) (p : Address) (hs : ¬stack e p) (hp : ¬initialized m a p) :
    (sFinal (successReturn s)).mem p = m p := by
  rw [sFinalMem]
  change s.mem p = _
  have hw : ¬Within (a.list + 24) (8 * count m a) p := by
    intro h'
    apply hp
    unfold initialized Within at *
    omega
  exact (st.unchanged p hw).trans ((stagedOutside h p hs).trans (publishedOutside h hc p hs hp))

theorem successfulResult {e m a c hi lo} (h : Ctx e m a c hi lo) (hn : count m a ≤ validatorLimit)
    (hc : sufficient m a) {s : CPU} (st : SuccessState e m a c hi lo s) :
    result m a ((sFinal (successReturn s)).reg 10#5).toNat (sFinal (successReturn s)).mem := by
  rw [sFinalMem, finalReg (successReturn s) 10#5 (by decide) (by decide)]
  change result m a (s.reg 10#5).toNat s.mem
  rw [st.status]
  have hs (off : Nat) (ho : off + 8 ≤ 24) :
      u64At s.mem (a.list + off) = u64At (publishCount e m a) (a.list + off) := by
    apply AllZero.readLE_agree
    intro i hi'
    have hf := fitsWord h.entry hc (off := off) ho
    have hp : Within (a.list + off) 8 (addr (a.list + off + i)) := by
      unfold Fits at hf
      unfold Within
      rw [show (addr (a.list + off + i)).toNat = a.list + off + i from Nat.mod_eq_of_lt (by omega)]
      omega
    have hwrite := wordInList hc ho hp
    have hnstack : ¬stack e (addr (a.list + off + i)) := fun h' => (h.admissible.stackApart _ h').2.2 hwrite
    have hnPayload : ¬Within (a.list + 24) (8 * count m a) (addr (a.list + off + i)) := by
      unfold Within at hp ⊢
      omega
    exact (st.unchanged _ hnPayload).trans (stagedOutside h _ hnstack)
  refine ⟨(successfulStatus m a hn hc).symm, ?_⟩
  rw [ite_eq_left (show (0#64).toNat = Status.OK by decide)]
  refine ⟨(hs 8 (by decide)).trans (publishedHeaders h hc).1,
    (hs 16 (by decide)).trans (publishedHeaders h hc).2, st.zeroed, ?_⟩
  intro p hp hninit
  exact successUntouched h hc st p (fun hs' => (h.admissible.stackApart _ hs').2.2 hp) hninit

theorem invalidResult {e m a c hi lo} (h : Ctx e m a c hi lo) (hn : validatorLimit < count m a) :
    result m a ((sFinal (sBadJoin e)).reg 10#5).toNat (sFinal (sBadJoin e)).mem := by
  rw [sFinalMem, invalidMem, finalReg (sBadJoin e) 10#5 (by decide) (by decide)]
  have hs : (sBadJoin e).reg 10#5 = 70#64 := by
    rw [sBadJoinReg]
    change (prepWide (sCountCheck e) 10#5 ((sCountCheck e).reg 0#5 + 70#64)).reg 10#5 = _
    rw [regSame _ _ _ (by decide), show (sCountCheck e).reg 0#5 = 0#64 by simp [CPU.reg], BitVec.zero_add]
  rw [hs]
  refine ⟨by simp only [expectedStatus, ite_eq_left hn]; rfl, ?_⟩
  rw [ite_eq_right (by decide)]
  exact fun p hp => savedOutside h p (fun hs' => (h.admissible.stackApart _ hs').2.2 hp)

theorem shortResult {e m a c hi lo} (h : Ctx e m a c hi lo) (hn : count m a ≤ validatorLimit)
    (hc : a.extent < required m a) :
    result m a ((sFinal (sShort e)).reg 10#5).toNat (sFinal (sShort e)).mem := by
  rw [sFinalMem, shortMem, finalReg (sShort e) 10#5 (by decide) (by decide)]
  have hs : (sShort e).reg 10#5 = 1#64 := by
    change (prep (sCapacityCheck e) 10#5 1#64).reg 10#5 = _
    exact regSame _ _ _ (by decide)
  rw [hs]
  refine ⟨by simp only [expectedStatus, ite_eq_right (Nat.not_lt.mpr hn), ite_eq_left hc]; rfl, ?_⟩
  rw [ite_eq_right (by decide)]
  exact fun p hp => savedOutside h p (fun hs' => (h.admissible.stackApart _ hs').2.2 hp)

end

end Lantern.Proofs.RISCV64.lantern_zero_deltas

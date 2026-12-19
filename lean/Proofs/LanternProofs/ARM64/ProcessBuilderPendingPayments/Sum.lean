import LanternProofs.BuilderPaymentsArithmetic
import LanternProofs.BuilderPaymentsRotation
import LanternProofs.ARM64.ProcessBuilderPendingPayments.Branches

namespace Lantern.Proofs.ARM64.ProcessBuilderPendingPayments

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.ProcessBuilderPendingPayments
open Lantern.Proofs.ProcessBuilderPendingPayments
open Lantern.Proofs.ARM64.lantern_get_total_active_balance (mkEvent)
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep conditionLo subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3800000
set_option maxRecDepth 16000

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p k n : Nat}

open Lantern.ARM64.ForkDataRoot (Stable platform store)
open Lantern.Reference.ForkDataRoot (Wrote)
open Lantern.ARM64



variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)

variable {acc : Nat}
private theorem addWithCarry64_false_sum (x y : BitVec 64) :
    (0#65 + (y.setWidth 65 + x.setWidth 65)).toNat = x.toNat + y.toNat := by
  have hx := x.isLt; have hy := y.isLt
  have hx65 : (x.setWidth 65).toNat = x.toNat := by
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
  have hy65 : (y.setWidth 65).toNat = y.toNat := by
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
  have hinner : (y.setWidth 65 + x.setWidth 65).toNat = y.toNat + x.toNat := by
    rw [BitVec.toNat_add, hy65, hx65]; exact Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toNat_add, show (0#65 : BitVec 65).toNat = 0 from rfl, hinner, Nat.zero_add,
    Nat.mod_eq_of_lt (by omega)]
  omega

private theorem addWithCarry64_false_c (x y : BitVec 64) :
    (AddWithCarry64 x y false).2.c = decide (2 ^ 64 ≤ x.toNat + y.toNat) := by
  unfold AddWithCarry64; dsimp only
  change (0#65 + (y.setWidth 65 + x.setWidth 65)).msb = decide (2 ^ 64 ≤ x.toNat + y.toNat)
  rw [BitVec.msb_eq_decide, addWithCarry64_false_sum]


def sumLog (e : Env) (a : Args) (idx : Nat) : List Event := [
    ev e 36 (rd (record a idx+80) 8),
    ev e 37,
    ev e 38]


theorem runSum (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read8 = m)
    (hi : idx < a.validators)
    (small : acc < 2^64)
    (h : Ready e 36 s)
    (g0 : get s 0 = addr (a.state))
    (g3 : get s 3 = addr (a.out))
    (g5 : get s 5 = addr (entryAt a a.count))
    (g6 : get s 6 = addr (a.count))
    (g11 : get s 11 = addr (header a))
    (g4 : get s 4 = addr (a.validators - idx))
    (g1 : get s 1 = addr (record a idx))
    (g2 : get s 2 = addr (current a))
    (g7 : get s 7 = addr (acc)) :
    ∃ t, Ready e (if 2^64 ≤ acc+(a.effective idx).toNat then 90 else 39) t ∧
      Segment e s t (sumLog e a idx) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 3 = addr (a.out) ∧
      get t 5 = addr (entryAt a a.count) ∧
      get t 6 = addr (a.count) ∧
      get t 11 = addr (header a) ∧
      get t 4 = addr (a.validators - idx) ∧
      get t 1 = addr (record a idx) ∧
      get t 2 = addr (current a) ∧
      get t 7 = addr (acc+(a.effective idx).toNat) := by
  let s36 := s
  have h36 : Ready e 36 s36 := h
  have b36 : s36.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s37,h37,p36,x36,r36,m36⟩ := readAt ha h36 (by decide) 8 1 80 (by decide) rfl
    (inRead ha h36 (itemSpan he hi (off:=80) (by decide) (by decide)).fit (itemSpan he hi (off:=80) (by decide) (by decide)).rd)
    (by rw [g1];apply plusAddr (y:=80);omega) ((a.effective idx).toNat) (by rw [b36,orig];exact he.effective idx hi)
  have b37 : s37.mem.read8 = s.mem.read8 := by rw [m36]

  let ps := (AddWithCarry64 (get s37 7) (get s37 8) false).2
  let s38 := ((put s37 7 (addr (acc+(a.effective idx).toNat))).setPState ps).advancePC
  have g7next : get s37 7 = addr acc := (r36 7 (by decide) (by decide)).trans g7
  have cpu : e.prog.evalInst (regOp .ADDS (r 7) (r 7) (r 8)) s37 = s38 := by
    have z : get s37 7 + get s37 8 = addr (acc+(a.effective idx).toNat) := by
      rw [g7next,x36];exact (BitVec.ofNat_add _ _).symm
    simp [s38,ps,regOp,Program.evalInst,execInstWithSvc,evalAddSub,shiftVal,shift64,
      State.readReg,State.writeReg,addWithCarry64_false_res]
    rw [← z]
  have r37 (j : Nat) (hj : j < 31) (ne : j ≠ 7) : get s38 j = get s37 j := by
    change get (put s37 7 _) j = _
    apply getPutOther
    intro eq
    have := congrArg BitVec.toNat eq;simp only [BitVec.toNat_ofNat] at this;omega
  have h38 : Ready e 38 s38 :=
    ⟨forward (s:=(put s37 7 (addr (acc+(a.effective idx).toNat))).setPState ps) h37.pc,h37.running,h37.sp,
      fun j l r => (r37 j (by omega) (by omega)).trans (h37.saved j l r),h37.stable⟩
  have p37 := one ha h37 (by decide) (op:=regOp .ADDS (r 7) (r 7) (r 8)) rfl rfl rfl cpu []
    (Event.mk.injEq .. |>.mpr ⟨h37.pc,h37.sp,rfl,rfl⟩)
  have m37 : s38.mem.read8 = s37.mem.read8 := rfl
  have x37 : get s38 7 = addr (acc+(a.effective idx).toNat) := by
    change get (put s37 7 _) 7 = _
    apply getPutSame
    decide
  have b38 : s38.mem.read8 = s.mem.read8 := by rw [m37];exact b37
  obtain ⟨s39,h39,p38,m38,r38⟩ := branch ha h38 (by decide) (j:=90) .CS 208
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (2^64 ≤ acc+(a.effective idx).toNat)
    (by change ps.c = true ↔ _;rw [addWithCarry64_false_c,g7next,x36,addrVal small,addrVal (a.effective idx).toNat_lt,decide_eq_true_eq])
  have b39 : s39.mem.read8 = s.mem.read8 := by rw [m38];exact b38
  exact ⟨_,
    h39,
    ((p36.join p37).join p38),
    b39,
    (by rw [r38 0, r37 0 (by decide) (by decide), r36 0 (by decide) (by decide), g0]),
    (by rw [r38 3, r37 3 (by decide) (by decide), r36 3 (by decide) (by decide), g3]),
    (by rw [r38 5, r37 5 (by decide) (by decide), r36 5 (by decide) (by decide), g5]),
    (by rw [r38 6, r37 6 (by decide) (by decide), r36 6 (by decide) (by decide), g6]),
    (by rw [r38 11, r37 11 (by decide) (by decide), r36 11 (by decide) (by decide), g11]),
    (by rw [r38 4, r37 4 (by decide) (by decide), r36 4 (by decide) (by decide), g4]),
    (by rw [r38 1, r37 1 (by decide) (by decide), r36 1 (by decide) (by decide), g1]),
    (by rw [r38 2, r37 2 (by decide) (by decide), r36 2 (by decide) (by decide), g2]),
    (by rw [r38 7, x37])⟩

end Lantern.Proofs.ARM64.ProcessBuilderPendingPayments

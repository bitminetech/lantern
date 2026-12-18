import LanternProofs.ARM64.ConsolidationUpdate.Select

namespace Lantern.Proofs.ARM64.ConsolidationUpdate

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ChurnUpdate Lantern.Proofs.ChurnUpdate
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

open Lantern.ARM64.ForkDataRoot (Stable platform field store)
open Lantern.Reference.ForkDataRoot (Wrote)
open Lantern.ARM64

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


theorem checkedAdd (ha : admitted e m a) (h : Data e m a s i) (hi : i+1 < 49)
    (d f : Nat) (dest : d = 3 ∨ d = 6) (o : BitVec 64)
    (target : atPC e (i+1) + o = atPC e 44)
    (op : inst e a i = regOp .ADDS (r d) (r d) (r f))
    (br : inst e a (i+1) = .bCond .CS o)
    {a1 a2 : Nat} (fit1 : a1 < 2^64) (fit2 : a2 < 2^64)
    (r1 : get s d = addr a1) (r2 : get s f = addr a2) :
    ∃ t, Data e m a t (if 2^64 ≤ a1+a2 then 44 else i+1+1) ∧
      Segment e s t [ev e i,ev e (i+1)] ∧ get t d = addr (a1+a2) ∧
      ∀ j, j < 31 → j ≠ d → get t j = get s j := by
  let ps := (AddWithCarry64 (get s d) (get s f) false).2
  let u := ((put s d (addr (a1+a2))).setPState ps).advancePC
  have cpu : e.prog.evalInst (regOp .ADDS (r d) (r d) (r f)) s = u := by
    have z : get s d + get s f = addr (a1+a2) := by rw [r1,r2];exact (BitVec.ofNat_add _ _).symm
    simp [u,ps,regOp,Program.evalInst,execInstWithSvc,evalAddSub,shiftVal,shift64,
      State.readReg,State.writeReg,addWithCarry64_false_res]
    rw [← z]
  have rd (j : Nat) (hj : j < 31) (ne : j ≠ d) : get u j = get s j := by
    change get (put s d _) j = _
    apply getPutOther
    intro eq
    have := congrArg BitVec.toNat eq;simp only [BitVec.toNat_ofNat] at this;omega
  have hu : Ready e (i+1) u :=
    ⟨forward (s:=(put s d (addr (a1+a2))).setPState ps) h.ready.pc,h.ready.running,h.ready.sp,
      fun j l r => (rd j (by omega) (by omega)).trans (h.ready.saved j l r),h.ready.stable⟩
  have w := one ha h.ready (by omega) op rfl rfl cpu [] (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.ready.sp,rfl,rfl⟩)
  obtain ⟨t,ht,wt,mt,rt⟩ := branch ha hu hi .CS o target br (2^64 ≤ a1+a2) (by
    change ps.c = true ↔ _
    rw [addWithCarry64_false_c,r1,r2,natAddr fit1,natAddr fit2,decide_eq_true_eq])
  refine ⟨t,h.carry ht mt (fun j hj => (rt j).trans (rd j (by omega) (by omega))),
    w.join wt,?_,fun j hj ne => (rt j).trans (rd j hj ne)⟩
  rw [rt]
  change get (put s d (addr (a1+a2))) d = _
  apply getPutSame
  rcases dest with rfl|rfl <;> decide

end Lantern.Proofs.ARM64.ConsolidationUpdate

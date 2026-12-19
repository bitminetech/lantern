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
def nextLog (e : Env) (_a : Args) : List Event := [
    ev e 39,
    ev e 40,
    ev e 41]


theorem runNext (ha : admitted e m a) (_he : Entry m a)
    (hi : idx < a.validators)
    (h : Ready e 39 s)
    (g0 : get s 0 = addr (a.state))
    (g3 : get s 3 = addr (a.out))
    (g5 : get s 5 = addr (entryAt a a.count))
    (g6 : get s 6 = addr (a.count))
    (g11 : get s 11 = addr (header a))
    (g4 : get s 4 = addr (a.validators - idx))
    (g1 : get s 1 = addr (record a idx))
    (g2 : get s 2 = addr (current a))
    (g7 : get s 7 = addr (acc)) :
    ∃ t, Ready e 29 t ∧
      Segment e s t (nextLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 3 = addr (a.out) ∧
      get t 5 = addr (entryAt a a.count) ∧
      get t 6 = addr (a.count) ∧
      get t 11 = addr (header a) ∧
      get t 4 = addr (a.validators-(idx+1)) ∧
      get t 1 = addr (record a (idx+1)) ∧
      get t 2 = addr (current a) ∧
      get t 7 = addr (acc) := by
  let s39 := s
  have h39 : Ready e 39 s39 := h
  have b39 : s39.mem.read8 = s.mem.read8 := rfl
  have cpu39 : e.prog.evalInst (immOp .ADD 1 1 0x80) s39 = (put s39 1 (addr (record a (idx+1)))).advancePC := by
    rw [Lantern.ARM64.ForkDataRoot.addImm,g1];exact congrArg (fun w => (put s39 1 w).advancePC) (plusAddr (record a idx) (128) (record a (idx+1)) (by unfold record;omega))
  obtain ⟨s40,h40,p39,x39,r39,m39⟩ := register ha h39 (by decide)
    (op:=immOp .ADD 1 1 0x80) rfl rfl rfl 1 (by decide) _ cpu39 [] (Event.mk.injEq .. |>.mpr ⟨h39.pc,h39.sp,rfl,rfl⟩)
  have b40 : s40.mem.read8 = s.mem.read8 := by rw [m39]
  have cpu40 : e.prog.evalInst (immOp .SUB 4 4 0x1) s40 = (put s40 4 (addr (a.validators-(idx+1)))).advancePC := by
    have step : e.prog.evalInst (immOp .SUB 4 4 1) s40 = (put s40 4 (get s40 4 - 1)).advancePC := by
      change (put s40 4 (AddWithCarry64 (get s40 4) (~~~1) true).1).advancePC = _
      rw [subResult]
    rw [step,r39 4 (by decide) (by decide),g4,decLeft hi]
  obtain ⟨s41,h41,p40,x40,r40,m40⟩ := register ha h40 (by decide)
    (op:=immOp .SUB 4 4 0x1) rfl rfl rfl 4 (by decide) _ cpu40 [] (Event.mk.injEq .. |>.mpr ⟨h40.pc,h40.sp,rfl,rfl⟩)
  have b41 : s41.mem.read8 = s.mem.read8 := by rw [m40];exact b40
  obtain ⟨s42,h42,p41,m41,r41⟩ := back41 ha h41
  have b42 : s42.mem.read8 = s.mem.read8 := by rw [m41];exact b41
  exact ⟨_,
    h42,
    ((p39.join p40).join p41),
    b42,
    (by rw [r41 0, r40 0 (by decide) (by decide), r39 0 (by decide) (by decide), g0]),
    (by rw [r41 3, r40 3 (by decide) (by decide), r39 3 (by decide) (by decide), g3]),
    (by rw [r41 5, r40 5 (by decide) (by decide), r39 5 (by decide) (by decide), g5]),
    (by rw [r41 6, r40 6 (by decide) (by decide), r39 6 (by decide) (by decide), g6]),
    (by rw [r41 11, r40 11 (by decide) (by decide), r39 11 (by decide) (by decide), g11]),
    (by rw [r41 4, x40]),
    (by rw [r41 1, r40 1 (by decide) (by decide), x39]),
    (by rw [r41 2, r40 2 (by decide) (by decide), r39 2 (by decide) (by decide), g2]),
    (by rw [r41 7, r40 7 (by decide) (by decide), r39 7 (by decide) (by decide), g7])⟩

end Lantern.Proofs.ARM64.ProcessBuilderPendingPayments

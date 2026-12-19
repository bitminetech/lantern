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
def rotateLog (e : Env) (_a : Args) : List Event := [
    ev e 83,
    ev e 84,
    ev e 85,
    ev e 86]


theorem runRotate (ha : admitted e m a) (_he : Entry m a)
    (hi : idx < 7*slots a)
    (h : Ready e 83 s)
    (g0 : get s 0 = addr (pay a idx))
    (g1 : get s 1 = addr (pay a (7*slots a + idx)))
    (g2 : get s 2 = addr (7*slots a - idx))
    (g3 : get s 3 = addr (a.out)) :
    ∃ t, Ready e (if idx+1 < 7*slots a then 80 else 87) t ∧
      Segment e s t (rotateLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (pay a (idx+1)) ∧
      get t 1 = addr (pay a (7*slots a+(idx+1))) ∧
      get t 2 = addr (7*slots a-(idx+1)) ∧
      get t 3 = addr (a.out) := by
  let s83 := s
  have h83 : Ready e 83 s83 := h
  have b83 : s83.mem.read8 = s.mem.read8 := rfl
  have cpu83 : e.prog.evalInst (immOp .ADD 1 1 0x8) s83 = (put s83 1 (addr (pay a (7*slots a+(idx+1))))).advancePC := by
    rw [Lantern.ARM64.ForkDataRoot.addImm,g1];exact congrArg (fun w => (put s83 1 w).advancePC) (plusAddr (pay a (7*slots a + idx)) (8) (pay a (7*slots a+(idx+1))) (by unfold pay;omega))
  obtain ⟨s84,h84,p83,x83,r83,m83⟩ := register ha h83 (by decide)
    (op:=immOp .ADD 1 1 0x8) rfl rfl rfl 1 (by decide) _ cpu83 [] (Event.mk.injEq .. |>.mpr ⟨h83.pc,h83.sp,rfl,rfl⟩)
  have b84 : s84.mem.read8 = s.mem.read8 := by rw [m83]
  have cpu84 : e.prog.evalInst (immOp .ADD 0 0 0x8) s84 = (put s84 0 (addr (pay a (idx+1)))).advancePC := by
    rw [Lantern.ARM64.ForkDataRoot.addImm,r83 0 (by decide) (by decide),g0];exact congrArg (fun w => (put s84 0 w).advancePC) (plusAddr (pay a idx) (8) (pay a (idx+1)) (by unfold pay;omega))
  obtain ⟨s85,h85,p84,x84,r84,m84⟩ := register ha h84 (by decide)
    (op:=immOp .ADD 0 0 0x8) rfl rfl rfl 0 (by decide) _ cpu84 [] (Event.mk.injEq .. |>.mpr ⟨h84.pc,h84.sp,rfl,rfl⟩)
  have b85 : s85.mem.read8 = s.mem.read8 := by rw [m84];exact b84
  have cpu85 : e.prog.evalInst (immOp .SUB 2 2 0x1) s85 = (put s85 2 (addr (7*slots a-(idx+1)))).advancePC := by
    have step : e.prog.evalInst (immOp .SUB 2 2 1) s85 = (put s85 2 (get s85 2 - 1)).advancePC := by
      change (put s85 2 (AddWithCarry64 (get s85 2) (~~~1) true).1).advancePC = _
      rw [subResult]
    rw [step,r84 2 (by decide) (by decide),r83 2 (by decide) (by decide),g2,decLeft hi]
  obtain ⟨s86,h86,p85,x85,r85,m85⟩ := register ha h85 (by decide)
    (op:=immOp .SUB 2 2 0x1) rfl rfl rfl 2 (by decide) _ cpu85 [] (Event.mk.injEq .. |>.mpr ⟨h85.pc,h85.sp,rfl,rfl⟩)
  have b86 : s86.mem.read8 = s.mem.read8 := by rw [m85];exact b85
  obtain ⟨s87,h87,p86,m86,r86⟩ := cbnz ha h86 (by decide) (j:=80) 2 (-24)
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (idx+1 < 7*slots a)
    (by rw [x85];exact nonzero hi (by have := slotBounds a;omega))
  have b87 : s87.mem.read8 = s.mem.read8 := by rw [m86];exact b86
  exact ⟨_,
    h87,
    (((p83.join p84).join p85).join p86),
    b87,
    (by rw [r86 0, r85 0 (by decide) (by decide), x84]),
    (by rw [r86 1, r85 1 (by decide) (by decide), r84 1 (by decide) (by decide), x83]),
    (by rw [r86 2, x85]),
    (by rw [r86 3, r85 3 (by decide) (by decide), r84 3 (by decide) (by decide), r83 3 (by decide) (by decide), g3])⟩

end Lantern.Proofs.ARM64.ProcessBuilderPendingPayments

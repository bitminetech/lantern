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
def doneLog (e : Env) (a : Args) : List Event := [
    ev e 87 (wr (a.out) 8),
    ev e 88]


theorem runDone (ha : admitted e m a) (he : Entry m a)
    (h : Ready e 87 s)
    (g3 : get s 3 = addr (a.out)) :
    ∃ t, Ready e 89 t ∧
      Segment e s t (doneLog e a) ∧
      Wrote s.mem.read8 t.mem.read8 (a.out) 8 (0) ∧
      get t 0 = addr (0) := by
  let s87 := s
  have h87 : Ready e 87 s87 := h
  have b87 : s87.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s88,h88,p87,wr87,r87⟩ := publish ha h87 (by decide)
    (outSpan he).fit (outSpan he).wr 31 3 0 rfl
    (by rw [g3];exact BitVec.add_zero _) (v:=0) (by decide) (by rw [ite_eq_left rfl];exact (by rfl))
  rw [b87] at wr87
  have b88 := wr87
  have cpu88 : e.prog.evalInst (movZ 0 0x0) s88 = (put s88 0 (addr (0))).advancePC := by
    rw [movZStep];rfl
  obtain ⟨s89,h89,p88,x88,r88,m88⟩ := register ha h88 (by decide)
    (op:=movZ 0 0x0) rfl rfl rfl 0 (by decide) _ cpu88 [] (Event.mk.injEq .. |>.mpr ⟨h88.pc,h88.sp,rfl,rfl⟩)
  have b89 : Wrote s.mem.read8 s89.mem.read8 (a.out) 8 (0) := by rw [m88];exact b88
  exact ⟨_,
    h89,
    (p87.join p88),
    b89,
    x88⟩

end Lantern.Proofs.ARM64.ProcessBuilderPendingPayments

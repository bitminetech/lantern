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
def advanceLog (e : Env) (_a : Args) : List Event := [
    ev e 70,
    ev e 71]


theorem runAdvance (ha : admitted e m a) (_he : Entry m a)
    (_hi : idx < slots a)
    (h : Ready e 70 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (pay a (7 * idx)))
    (g2 : get s 2 = addr (slots a - idx))
    (g3 : get s 3 = addr (a.out))
    (g4 : get s 4 = addr (quorum a))
    (g5 : get s 5 = addr (entryAt a (a.count+k)))
    (g6 : get s 6 = addr (a.count+k))
    (g11 : get s 11 = addr (header a)) :
    ∃ t, Ready e 72 t ∧
      Segment e s t (advanceLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 1 = addr (pay a (7 * idx)) ∧
      get t 2 = addr (slots a - idx) ∧
      get t 3 = addr (a.out) ∧
      get t 4 = addr (quorum a) ∧
      get t 5 = addr (entryAt a (a.count+(k+1))) ∧
      get t 6 = addr (a.count+(k+1)) ∧
      get t 11 = addr (header a) := by
  let s70 := s
  have h70 : Ready e 70 s70 := h
  have b70 : s70.mem.read8 = s.mem.read8 := rfl
  have cpu70 : e.prog.evalInst (immOp .ADD 5 5 0x28) s70 = (put s70 5 (addr (entryAt a (a.count+(k+1))))).advancePC := by
    rw [Lantern.ARM64.ForkDataRoot.addImm,g5];exact congrArg (fun w => (put s70 5 w).advancePC) (plusAddr (entryAt a (a.count+k)) (40) (entryAt a (a.count+(k+1))) (by unfold entryAt;omega))
  obtain ⟨s71,h71,p70,x70,r70,m70⟩ := register ha h70 (by decide)
    (op:=immOp .ADD 5 5 0x28) rfl rfl rfl 5 (by decide) _ cpu70 [] (Event.mk.injEq .. |>.mpr ⟨h70.pc,h70.sp,rfl,rfl⟩)
  have b71 : s71.mem.read8 = s.mem.read8 := by rw [m70]
  have cpu71 : e.prog.evalInst (immOp .ADD 6 6 0x1) s71 = (put s71 6 (addr (a.count+(k+1)))).advancePC := by
    rw [Lantern.ARM64.ForkDataRoot.addImm,r70 6 (by decide) (by decide),g6];exact congrArg (fun w => (put s71 6 w).advancePC) (plusAddr (a.count+k) (1) (a.count+(k+1)) (by omega))
  obtain ⟨s72,h72,p71,x71,r71,m71⟩ := register ha h71 (by decide)
    (op:=immOp .ADD 6 6 0x1) rfl rfl rfl 6 (by decide) _ cpu71 [] (Event.mk.injEq .. |>.mpr ⟨h71.pc,h71.sp,rfl,rfl⟩)
  have b72 : s72.mem.read8 = s.mem.read8 := by rw [m71];exact b71
  exact ⟨_,
    h72,
    (p70.join p71),
    b72,
    (by rw [r71 0 (by decide) (by decide), r70 0 (by decide) (by decide), g0]),
    (by rw [r71 1 (by decide) (by decide), r70 1 (by decide) (by decide), g1]),
    (by rw [r71 2 (by decide) (by decide), r70 2 (by decide) (by decide), g2]),
    (by rw [r71 3 (by decide) (by decide), r70 3 (by decide) (by decide), g3]),
    (by rw [r71 4 (by decide) (by decide), r70 4 (by decide) (by decide), g4]),
    (by rw [r71 5 (by decide) (by decide), x70]),
    x71,
    (by rw [r71 11 (by decide) (by decide), r70 11 (by decide) (by decide), g11])⟩

end Lantern.Proofs.ARM64.ProcessBuilderPendingPayments

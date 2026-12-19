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
def raiseLog (e : Env) (_a : Args) : List Event := [
    ev e 46]


theorem runRaise (ha : admitted e m a) (_he : Entry m a)
    (h : Ready e 46 s)
    (g0 : get s 0 = addr (a.state))
    (g3 : get s 3 = addr (a.out))
    (g5 : get s 5 = addr (entryAt a a.count))
    (g6 : get s 6 = addr (a.count))
    (g11 : get s 11 = addr (header a))
    (g8 : get s 8 = addr (1000000000)) :
    ∃ t, Ready e 47 t ∧
      Segment e s t (raiseLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 3 = addr (a.out) ∧
      get t 5 = addr (entryAt a a.count) ∧
      get t 6 = addr (a.count) ∧
      get t 11 = addr (header a) ∧
      get t 7 = addr (1000000000) := by
  let s46 := s
  have h46 : Ready e 46 s46 := h
  have b46 : s46.mem.read8 = s.mem.read8 := rfl
  have cpu46 : e.prog.evalInst (.logicalShift .W64 .ORR (r 7) .xzr (r 8) .LSL 0) s46 = (put s46 7 (addr (1000000000))).advancePC := by
    have mv : e.prog.evalInst (.logicalShift .W64 .ORR (r 7) .xzr (r 8) .LSL 0) s46 = (put s46 7 (get s46 8)).advancePC := by
      simp [Program.evalInst,execInstWithSvc,execLogicalShift,evalLogical,
        shiftVal,shift64,State.writeReg,State.readReg,show s46.readReg64 .xzr = 0#64 from rfl]
    rw [mv,g8]
  obtain ⟨s47,h47,p46,x46,r46,m46⟩ := register ha h46 (by decide)
    (op:=.logicalShift .W64 .ORR (r 7) .xzr (r 8) .LSL 0) rfl rfl rfl 7 (by decide) _ cpu46 [] (Event.mk.injEq .. |>.mpr ⟨h46.pc,h46.sp,rfl,rfl⟩)
  have b47 : s47.mem.read8 = s.mem.read8 := by rw [m46]
  exact ⟨_,
    h47,
    p46,
    b47,
    (by rw [r46 0 (by decide) (by decide), g0]),
    (by rw [r46 3 (by decide) (by decide), g3]),
    (by rw [r46 5 (by decide) (by decide), g5]),
    (by rw [r46 6 (by decide) (by decide), g6]),
    (by rw [r46 11 (by decide) (by decide), g11]),
    x46⟩

end Lantern.Proofs.ARM64.ProcessBuilderPendingPayments

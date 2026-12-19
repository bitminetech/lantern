import LanternProofs.GetBuilderWithdrawals
import LanternProofs.ARM64.GetBuilderWithdrawals.Branches

namespace Lantern.Proofs.ARM64.GetBuilderWithdrawals

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.GetBuilderWithdrawals
open Lantern.Proofs.GetBuilderWithdrawals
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

def trimLog (e : Env) (_a : Args) : List Event := [
    ev e 11]


theorem runTrim (ha : admitted e m a)
    (h : Ready e 11 s) (orig : s.mem.read8 = m)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (a.number))
    (g3 : get s 3 = addr (a.out))
    (g5 : get s 5 = addr (field a))
    (g4 : get s 4 = addr (a.queued)) :
    ∃ t, Ready e 12 t ∧
      Segment e s t (trimLog e a) ∧
      t.mem.read8 = m ∧
      get t 0 = addr (a.state) ∧
      get t 1 = addr (a.number) ∧
      get t 3 = addr (a.out) ∧
      get t 5 = addr (field a) ∧
      get t 2 = addr (a.queued) := by
  let s11 := s
  have h11 : Ready e 11 s11 := h
  have b11 : s11.mem.read8 = m := orig
  have cpu11 : e.prog.evalInst (.logicalShift .W64 .ORR (r 2) .xzr (r 4) .LSL 0) s11 = (put s11 2 (addr (a.queued))).advancePC := by
    simp [Program.evalInst,execInstWithSvc,State.readReg,State.writeReg,evalLogical,shiftVal,shift64];exact congrArg (fun w => (put s11 2 w).advancePC) g4
  obtain ⟨s12,h12,p11,x11,r11,m11⟩ := register ha h11 (by decide)
    (op:=.logicalShift .W64 .ORR (r 2) .xzr (r 4) .LSL 0) rfl rfl rfl 2 (by decide) _ cpu11 [] (Event.mk.injEq .. |>.mpr ⟨h11.pc,h11.sp,rfl,rfl⟩)
  have b12 : s12.mem.read8 = m := by rw [m11];exact b11
  exact ⟨_,
    h12,
    p11,
    b12,
    (by rw [r11 0 (by decide) (by decide), g0]),
    (by rw [r11 1 (by decide) (by decide), g1]),
    (by rw [r11 3 (by decide) (by decide), g3]),
    (by rw [r11 5 (by decide) (by decide), g5]),
    x11⟩

end Lantern.Proofs.ARM64.GetBuilderWithdrawals

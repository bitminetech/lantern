import LanternProofs.InactivityArithmetic
import LanternProofs.InactivityFold
import LanternProofs.ARM64.ProcessInactivityUpdates.Branches

namespace Lantern.Proofs.ARM64.ProcessInactivityUpdates

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.ProcessInactivityUpdates
open Lantern.Proofs.ProcessInactivityUpdates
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
open EthLib.Consensus (hasFlag)
def subLog (e : Env) (_a : Args) : List Event := [
    ev e 68]


theorem runSub (ha : admitted e m a) (_he : Entry m a)
    (lo : recovery a ≤ n)
    (h : Ready e 68 s)
    (g0 : get s 0 = addr (source a idx))
    (g1 : get s 1 = addr (biasPtr a))
    (g2 : get s 2 = addr (recovery a))
    (g3 : get s 3 = addr (a.out))
    (g4 : get s 4 = addr (current a))
    (g5 : get s 5 = addr (atFlag a idx))
    (g6 : get s 6 = addr (dest a idx))
    (g7 : get s 7 = addr (a.validators - idx))
    (g8 : get s 8 = addr (n)) :
    ∃ t, Ready e 69 t ∧
      Segment e s t (subLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (source a idx) ∧
      get t 1 = addr (biasPtr a) ∧
      get t 2 = addr (recovery a) ∧
      get t 3 = addr (a.out) ∧
      get t 4 = addr (current a) ∧
      get t 5 = addr (atFlag a idx) ∧
      get t 6 = addr (dest a idx) ∧
      get t 7 = addr (a.validators - idx) ∧
      get t 8 = addr (n-recovery a) := by
  let s68 := s
  have h68 : Ready e 68 s68 := h
  have b68 : s68.mem.read8 = s.mem.read8 := rfl
  have cpu68 : e.prog.evalInst (.addSubShift .W64 .SUB (r 8) (r 8) (r 2) .LSL 0) s68 = (put s68 8 (addr (n-recovery a))).advancePC := by
    change e.prog.evalInst (regOp .SUB (r 8) (r 8) (r 2)) s68 = _
    rw [subRegStep,g8,g2,addrDiff lo]
  obtain ⟨s69,h69,p68,x68,r68,m68⟩ := register ha h68 (by decide)
    (op:=.addSubShift .W64 .SUB (r 8) (r 8) (r 2) .LSL 0) rfl rfl rfl 8 (by decide) _ cpu68 [] (Event.mk.injEq .. |>.mpr ⟨h68.pc,h68.sp,rfl,rfl⟩)
  have b69 : s69.mem.read8 = s.mem.read8 := by rw [m68]
  exact ⟨_,
    h69,
    p68,
    b69,
    (by rw [r68 0 (by decide) (by decide), g0]),
    (by rw [r68 1 (by decide) (by decide), g1]),
    (by rw [r68 2 (by decide) (by decide), g2]),
    (by rw [r68 3 (by decide) (by decide), g3]),
    (by rw [r68 4 (by decide) (by decide), g4]),
    (by rw [r68 5 (by decide) (by decide), g5]),
    (by rw [r68 6 (by decide) (by decide), g6]),
    (by rw [r68 7 (by decide) (by decide), g7]),
    x68⟩

end Lantern.Proofs.ARM64.ProcessInactivityUpdates

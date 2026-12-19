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
def invalidtimeLog (e : Env) (_a : Args) : List Event := [
    ev e 22,
    ev e 23]


theorem runInvalidTime (ha : admitted e m a) (_he : Entry m a)
    (h : Ready e 22 s)
    (g0 : get s 0 = addr (a.state))
    (_g1 : get s 1 = addr (a.config))
    (g3 : get s 3 = addr (a.out))
    (g7 : get s 7 = addr (a.validators))
    (g10 : get s 10 = addr (field a))
    (g4 : get s 4 = addr (current a))
    (g2 : get s 2 = addr (0))
    (g11 : get s 11 = addr (flagsField a)) :
    ∃ t, Ready e 29 t ∧
      Segment e s t (invalidtimeLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 1 = addr (0) ∧
      get t 3 = addr (a.out) ∧
      get t 7 = addr (a.validators) ∧
      get t 10 = addr (field a) ∧
      get t 4 = addr (current a) ∧
      get t 2 = addr (0) ∧
      get t 11 = addr (flagsField a) := by
  let s22 := s
  have h22 : Ready e 22 s22 := h
  have b22 : s22.mem.read8 = s.mem.read8 := rfl
  have cpu22 : e.prog.evalInst (movZ 1 0x0) s22 = (put s22 1 (addr (0))).advancePC := by
    rw [movZStep];rfl
  obtain ⟨s23,h23,p22,x22,r22,m22⟩ := register ha h22 (by decide)
    (op:=movZ 1 0x0) rfl rfl rfl 1 (by decide) _ cpu22 [] (Event.mk.injEq .. |>.mpr ⟨h22.pc,h22.sp,rfl,rfl⟩)
  have b23 : s23.mem.read8 = s.mem.read8 := by rw [m22]
  obtain ⟨s24,h24,p23,m23,r23⟩ := back23 ha h23
  have b24 : s24.mem.read8 = s.mem.read8 := by rw [m23];exact b23
  exact ⟨_,
    h24,
    (p22.join p23),
    b24,
    (by rw [r23 0, r22 0 (by decide) (by decide), g0]),
    (by rw [r23 1, x22]),
    (by rw [r23 3, r22 3 (by decide) (by decide), g3]),
    (by rw [r23 7, r22 7 (by decide) (by decide), g7]),
    (by rw [r23 10, r22 10 (by decide) (by decide), g10]),
    (by rw [r23 4, r22 4 (by decide) (by decide), g4]),
    (by rw [r23 2, r22 2 (by decide) (by decide), g2]),
    (by rw [r23 11, r22 11 (by decide) (by decide), g11])⟩

end Lantern.Proofs.ARM64.ProcessInactivityUpdates

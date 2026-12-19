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
def clampLog (e : Env) (_a : Args) : List Event := [
    ev e 66,
    ev e 67]


theorem runClamp (ha : admitted e m a) (_he : Entry m a)
    (h : Ready e 66 s)
    (g0 : get s 0 = addr (source a idx))
    (g1 : get s 1 = addr (biasPtr a))
    (g2 : get s 2 = addr (recovery a))
    (g3 : get s 3 = addr (a.out))
    (g4 : get s 4 = addr (current a))
    (g5 : get s 5 = addr (atFlag a idx))
    (g6 : get s 6 = addr (dest a idx))
    (g7 : get s 7 = addr (a.validators - idx)) :
    ∃ t, Ready e 69 t ∧
      Segment e s t (clampLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (source a idx) ∧
      get t 1 = addr (biasPtr a) ∧
      get t 2 = addr (recovery a) ∧
      get t 3 = addr (a.out) ∧
      get t 4 = addr (current a) ∧
      get t 5 = addr (atFlag a idx) ∧
      get t 6 = addr (dest a idx) ∧
      get t 7 = addr (a.validators - idx) ∧
      get t 8 = addr (0) := by
  let s66 := s
  have h66 : Ready e 66 s66 := h
  have b66 : s66.mem.read8 = s.mem.read8 := rfl
  have cpu66 : e.prog.evalInst (movZ 8 0x0) s66 = (put s66 8 (addr (0))).advancePC := by
    rw [movZStep];rfl
  obtain ⟨s67,h67,p66,x66,r66,m66⟩ := register ha h66 (by decide)
    (op:=movZ 8 0x0) rfl rfl rfl 8 (by decide) _ cpu66 [] (Event.mk.injEq .. |>.mpr ⟨h66.pc,h66.sp,rfl,rfl⟩)
  have b67 : s67.mem.read8 = s.mem.read8 := by rw [m66]
  obtain ⟨s68,h68,p67,m67,r67⟩ := back67 ha h67
  have b68 : s68.mem.read8 = s.mem.read8 := by rw [m67];exact b67
  exact ⟨_,
    h68,
    (p66.join p67),
    b68,
    (by rw [r67 0, r66 0 (by decide) (by decide), g0]),
    (by rw [r67 1, r66 1 (by decide) (by decide), g1]),
    (by rw [r67 2, r66 2 (by decide) (by decide), g2]),
    (by rw [r67 3, r66 3 (by decide) (by decide), g3]),
    (by rw [r67 4, r66 4 (by decide) (by decide), g4]),
    (by rw [r67 5, r66 5 (by decide) (by decide), g5]),
    (by rw [r67 6, r66 6 (by decide) (by decide), g6]),
    (by rw [r67 7, r66 7 (by decide) (by decide), g7]),
    (by rw [r67 8, x66])⟩

end Lantern.Proofs.ARM64.ProcessInactivityUpdates

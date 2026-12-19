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
def decLog (e : Env) (_a : Args) : List Event := [
    ev e 49,
    ev e 50]


theorem runDec (ha : admitted e m a) (_he : Entry m a)
    (nz : (a.scores idx).toNat ≠ 0)
    (h : Ready e 49 s)
    (g0 : get s 0 = addr (source a idx))
    (g1 : get s 1 = addr (biasPtr a))
    (g2 : get s 2 = addr (recovery a))
    (g3 : get s 3 = addr (a.out))
    (g4 : get s 4 = addr (current a))
    (g5 : get s 5 = addr (atFlag a idx))
    (g6 : get s 6 = addr (dest a idx))
    (g7 : get s 7 = addr (a.validators - idx))
    (g8 : get s 8 = addr ((a.scores idx).toNat)) :
    ∃ t, Ready e 63 t ∧
      Segment e s t (decLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (source a idx) ∧
      get t 1 = addr (biasPtr a) ∧
      get t 2 = addr (recovery a) ∧
      get t 3 = addr (a.out) ∧
      get t 4 = addr (current a) ∧
      get t 5 = addr (atFlag a idx) ∧
      get t 6 = addr (dest a idx) ∧
      get t 7 = addr (a.validators - idx) ∧
      get t 8 = addr ((a.scores idx).toNat-1) := by
  let s49 := s
  have h49 : Ready e 49 s49 := h
  have b49 : s49.mem.read8 = s.mem.read8 := rfl
  have cpu49 : e.prog.evalInst (immOp .SUB 8 8 0x1) s49 = (put s49 8 (addr ((a.scores idx).toNat-1))).advancePC := by
    have step : e.prog.evalInst (immOp .SUB 8 8 1) s49 = (put s49 8 (get s49 8 - 1)).advancePC := by
      change (put s49 8 (AddWithCarry64 (get s49 8) (~~~1) true).1).advancePC = _
      rw [subResult]
    rw [step,g8,subOne nz]
  obtain ⟨s50,h50,p49,x49,r49,m49⟩ := register ha h49 (by decide)
    (op:=immOp .SUB 8 8 0x1) rfl rfl rfl 8 (by decide) _ cpu49 [] (Event.mk.injEq .. |>.mpr ⟨h49.pc,h49.sp,rfl,rfl⟩)
  have b50 : s50.mem.read8 = s.mem.read8 := by rw [m49]
  obtain ⟨s51,h51,p50,m50,r50⟩ := back50 ha h50
  have b51 : s51.mem.read8 = s.mem.read8 := by rw [m50];exact b50
  exact ⟨_,
    h51,
    (p49.join p50),
    b51,
    (by rw [r50 0, r49 0 (by decide) (by decide), g0]),
    (by rw [r50 1, r49 1 (by decide) (by decide), g1]),
    (by rw [r50 2, r49 2 (by decide) (by decide), g2]),
    (by rw [r50 3, r49 3 (by decide) (by decide), g3]),
    (by rw [r50 4, r49 4 (by decide) (by decide), g4]),
    (by rw [r50 5, r49 5 (by decide) (by decide), g5]),
    (by rw [r50 6, r49 6 (by decide) (by decide), g6]),
    (by rw [r50 7, r49 7 (by decide) (by decide), g7]),
    (by rw [r50 8, x49])⟩

end Lantern.Proofs.ARM64.ProcessInactivityUpdates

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
def nextLog (e : Env) (_a : Args) : List Event := [
    ev e 70,
    ev e 71,
    ev e 72,
    ev e 73,
    ev e 74]


theorem runNext (ha : admitted e m a) (_he : Entry m a)
    (hi : idx < a.validators)
    (h : Ready e 70 s)
    (g0 : get s 0 = addr (source a idx))
    (g1 : get s 1 = addr (biasPtr a))
    (g2 : get s 2 = addr (recovery a))
    (g3 : get s 3 = addr (a.out))
    (g4 : get s 4 = addr (current a))
    (g5 : get s 5 = addr (atFlag a idx))
    (g6 : get s 6 = addr (dest a idx))
    (g7 : get s 7 = addr (a.validators - idx)) :
    ∃ t, Ready e 35 t ∧
      Segment e s t (nextLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (source a (idx+1)) ∧
      get t 1 = addr (biasPtr a) ∧
      get t 2 = addr (recovery a) ∧
      get t 3 = addr (a.out) ∧
      get t 4 = addr (current a) ∧
      get t 5 = addr (atFlag a (idx+1)) ∧
      get t 6 = addr (dest a (idx+1)) ∧
      get t 7 = addr (a.validators-(idx+1)) := by
  let s70 := s
  have h70 : Ready e 70 s70 := h
  have b70 : s70.mem.read8 = s.mem.read8 := rfl
  have cpu70 : e.prog.evalInst (immOp .ADD 0 0 0x80) s70 = (put s70 0 (addr (source a (idx+1)))).advancePC := by
    rw [Lantern.ARM64.ForkDataRoot.addImm,g0];exact congrArg (fun w => (put s70 0 w).advancePC) (sourceNext a idx)
  obtain ⟨s71,h71,p70,x70,r70,m70⟩ := register ha h70 (by decide)
    (op:=immOp .ADD 0 0 0x80) rfl rfl rfl 0 (by decide) _ cpu70 [] (Event.mk.injEq .. |>.mpr ⟨h70.pc,h70.sp,rfl,rfl⟩)
  have b71 : s71.mem.read8 = s.mem.read8 := by rw [m70]
  have cpu71 : e.prog.evalInst (immOp .ADD 5 5 0x1) s71 = (put s71 5 (addr (atFlag a (idx+1)))).advancePC := by
    rw [Lantern.ARM64.ForkDataRoot.addImm,r70 5 (by decide) (by decide),g5];exact congrArg (fun w => (put s71 5 w).advancePC) (flagNext a idx)
  obtain ⟨s72,h72,p71,x71,r71,m71⟩ := register ha h71 (by decide)
    (op:=immOp .ADD 5 5 0x1) rfl rfl rfl 5 (by decide) _ cpu71 [] (Event.mk.injEq .. |>.mpr ⟨h71.pc,h71.sp,rfl,rfl⟩)
  have b72 : s72.mem.read8 = s.mem.read8 := by rw [m71];exact b71
  have cpu72 : e.prog.evalInst (immOp .ADD 6 6 0x8) s72 = (put s72 6 (addr (dest a (idx+1)))).advancePC := by
    rw [Lantern.ARM64.ForkDataRoot.addImm,r71 6 (by decide) (by decide),r70 6 (by decide) (by decide),g6];exact congrArg (fun w => (put s72 6 w).advancePC) (destNext a idx)
  obtain ⟨s73,h73,p72,x72,r72,m72⟩ := register ha h72 (by decide)
    (op:=immOp .ADD 6 6 0x8) rfl rfl rfl 6 (by decide) _ cpu72 [] (Event.mk.injEq .. |>.mpr ⟨h72.pc,h72.sp,rfl,rfl⟩)
  have b73 : s73.mem.read8 = s.mem.read8 := by rw [m72];exact b72
  have cpu73 : e.prog.evalInst (immOp .SUB 7 7 0x1) s73 = (put s73 7 (addr (a.validators-(idx+1)))).advancePC := by
    have step : e.prog.evalInst (immOp .SUB 7 7 1) s73 = (put s73 7 (get s73 7 - 1)).advancePC := by
      change (put s73 7 (AddWithCarry64 (get s73 7) (~~~1) true).1).advancePC = _
      rw [subResult]
    rw [step,r72 7 (by decide) (by decide),r71 7 (by decide) (by decide),r70 7 (by decide) (by decide),g7,decLeft hi]
  obtain ⟨s74,h74,p73,x73,r73,m73⟩ := register ha h73 (by decide)
    (op:=immOp .SUB 7 7 0x1) rfl rfl rfl 7 (by decide) _ cpu73 [] (Event.mk.injEq .. |>.mpr ⟨h73.pc,h73.sp,rfl,rfl⟩)
  have b74 : s74.mem.read8 = s.mem.read8 := by rw [m73];exact b73
  obtain ⟨s75,h75,p74,m74,r74⟩ := back74 ha h74
  have b75 : s75.mem.read8 = s.mem.read8 := by rw [m74];exact b74
  exact ⟨_,
    h75,
    ((((p70.join p71).join p72).join p73).join p74),
    b75,
    (by rw [r74 0, r73 0 (by decide) (by decide), r72 0 (by decide) (by decide), r71 0 (by decide) (by decide), x70]),
    (by rw [r74 1, r73 1 (by decide) (by decide), r72 1 (by decide) (by decide), r71 1 (by decide) (by decide), r70 1 (by decide) (by decide), g1]),
    (by rw [r74 2, r73 2 (by decide) (by decide), r72 2 (by decide) (by decide), r71 2 (by decide) (by decide), r70 2 (by decide) (by decide), g2]),
    (by rw [r74 3, r73 3 (by decide) (by decide), r72 3 (by decide) (by decide), r71 3 (by decide) (by decide), r70 3 (by decide) (by decide), g3]),
    (by rw [r74 4, r73 4 (by decide) (by decide), r72 4 (by decide) (by decide), r71 4 (by decide) (by decide), r70 4 (by decide) (by decide), g4]),
    (by rw [r74 5, r73 5 (by decide) (by decide), r72 5 (by decide) (by decide), x71]),
    (by rw [r74 6, r73 6 (by decide) (by decide), x72]),
    (by rw [r74 7, x73])⟩

end Lantern.Proofs.ARM64.ProcessInactivityUpdates

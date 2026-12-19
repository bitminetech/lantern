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
def doneLog (e : Env) (a : Args) : List Event := [
    ev e 75 (wr (a.out) 8),
    ev e 76]


theorem runDone (ha : admitted e m a) (he : Entry m a)
    (h : Ready e 75 s)
    (g3 : get s 3 = addr (a.out)) :
    ∃ t, Ready e 77 t ∧
      Segment e s t (doneLog e a) ∧
      Wrote s.mem.read8 t.mem.read8 (a.out) 8 (0) ∧
      get t 0 = addr (0) := by
  let s75 := s
  have h75 : Ready e 75 s75 := h
  have b75 : s75.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s76,h76,p75,wr75,r75⟩ := publish ha h75 (by decide)
    (outSpan he).fit (outSpan he).wr 31 3 0 rfl
    (by rw [g3];exact BitVec.add_zero _) (v:=0) (by decide) (by rw [ite_eq_left rfl];exact (by rfl))
  rw [b75] at wr75
  have b76 := wr75
  have cpu76 : e.prog.evalInst (movZ 0 0x0) s76 = (put s76 0 (addr (0))).advancePC := by
    rw [movZStep];rfl
  obtain ⟨s77,h77,p76,x76,r76,m76⟩ := register ha h76 (by decide)
    (op:=movZ 0 0x0) rfl rfl rfl 0 (by decide) _ cpu76 [] (Event.mk.injEq .. |>.mpr ⟨h76.pc,h76.sp,rfl,rfl⟩)
  have b77 : Wrote s.mem.read8 s77.mem.read8 (a.out) 8 (0) := by rw [m76];exact b76
  exact ⟨_,
    h77,
    (p75.join p76),
    b77,
    x76⟩

end Lantern.Proofs.ARM64.ProcessInactivityUpdates

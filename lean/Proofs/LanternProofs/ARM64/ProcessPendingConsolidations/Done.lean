import LanternProofs.ConsolidationsArithmetic
import LanternProofs.ConsolidationsFold
import LanternProofs.ARM64.ProcessPendingConsolidations.Branches

namespace Lantern.Proofs.ARM64.ProcessPendingConsolidations

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.ProcessPendingConsolidations
open Lantern.Proofs.ProcessPendingConsolidations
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

variable {xs : Array UInt64}
variable {j : Nat}
def doneLog (e : Env) (a : Args) : List Event := [
    ev e 63 (wr (a.out) 8),
    ev e 64]


theorem runDone (ha : admitted e m a) (he : Entry m a)
    (h : Ready e 63 s)
    (g3 : get s 3 = addr (a.out)) :
    ∃ t, Ready e 65 t ∧
      Segment e s t (doneLog e a) ∧
      Wrote s.mem.read8 t.mem.read8 (a.out) 8 (0) ∧
      get t 0 = addr (0) := by
  let s63 := s
  have h63 : Ready e 63 s63 := h
  have b63 : s63.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s64,h64,p63,wr63,r63⟩ := publish ha h63 (by decide)
    (outSpan he).fit (outSpan he).wr 31 3 0 rfl
    (by rw [g3];exact BitVec.add_zero _) (v:=0) (by decide) (by rw [ite_eq_left rfl];exact (by rfl))
  rw [b63] at wr63
  have b64 := wr63
  have cpu64 : e.prog.evalInst (movZ 0 0x0) s64 = (put s64 0 (addr (0))).advancePC := by
    rw [movZStep];rfl
  obtain ⟨s65,h65,p64,x64,r64,m64⟩ := register ha h64 (by decide)
    (op:=movZ 0 0x0) rfl rfl rfl 0 (by decide) _ cpu64 [] (Event.mk.injEq .. |>.mpr ⟨h64.pc,h64.sp,rfl,rfl⟩)
  have b65 : Wrote s.mem.read8 s65.mem.read8 (a.out) 8 (0) := by rw [m64];exact b64
  exact ⟨_,
    h65,
    (p63.join p64),
    b65,
    x64⟩

end Lantern.Proofs.ARM64.ProcessPendingConsolidations

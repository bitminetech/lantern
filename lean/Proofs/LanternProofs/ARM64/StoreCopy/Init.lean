import LanternProofs.StoreResizeArithmetic
import LanternProofs.ARM64.StoreCopy.CpuLemmas

namespace Lantern.Proofs.ARM64.StoreCopy

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.StoreCopy
open Lantern.Proofs.StoreCopy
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

open Lantern.ARM64.ForkDataRoot (Stable platform field store)
open Lantern.Reference.ForkDataRoot (Wrote)
open Lantern.ARM64



variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.StoreSize (nodeStride)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {j : Nat}
def initLog (e : Env) (_a : Args) : List Event := [
    ev e 93]


theorem runInit (ha : admitted e m a) (_he : Entry m a)
    (h : Ready e 93 s)
    (g5 : get s 5 = addr (a.validators-a.count))
    (g7 : get s 7 = addr (cell a a.count)) :
    ∃ t, Ready e 94 t ∧
      Segment e s t (initLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 5 = addr (a.validators-a.count) ∧
      get t 7 = addr (cell a a.count) ∧
      get t 4 = addr (2^64-1) := by
  let s93 := s
  have h93 : Ready e 93 s93 := h
  have b93 : s93.mem.read8 = s.mem.read8 := rfl
  have cpu93 : e.prog.evalInst (.moveWide .W64 .MOVN (r 4) 0 0) s93 = (put s93 4 (addr (2^64-1))).advancePC := by
    rfl
  obtain ⟨s94,h94,p93,x93,r93,m93⟩ := register ha h93 (by decide)
    (op:=.moveWide .W64 .MOVN (r 4) 0 0) rfl rfl rfl 4 (by decide) _ cpu93 [] (Event.mk.injEq .. |>.mpr ⟨h93.pc,h93.sp,rfl,rfl⟩)
  have b94 : s94.mem.read8 = s.mem.read8 := by rw [m93]
  exact ⟨_,
    h94,
    p93,
    b94,
    (by rw [r93 5 (by decide) (by decide), g5]),
    (by rw [r93 7 (by decide) (by decide), g7]),
    x93⟩

end Lantern.Proofs.ARM64.StoreCopy

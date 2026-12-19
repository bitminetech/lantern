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
def goodLog (e : Env) (_a : Args) : List Event := [
    ev e 101]


theorem runGood (ha : admitted e m a)
    (h : Ready e 101 s) :
    ∃ t, Ready e 102 t ∧
      Segment e s t (goodLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (0) := by
  let s101 := s
  have h101 : Ready e 101 s101 := h
  have b101 : s101.mem.read8 = s.mem.read8 := rfl
  have cpu101 : e.prog.evalInst (movZ 0 0x0) s101 = (put s101 0 (addr (0))).advancePC := by
    rw [movZStep];rfl
  obtain ⟨s102,h102,p101,x101,r101,m101⟩ := register ha h101 (by decide)
    (op:=movZ 0 0x0) rfl rfl rfl 0 (by decide) _ cpu101 [] (Event.mk.injEq .. |>.mpr ⟨h101.pc,h101.sp,rfl,rfl⟩)
  have b102 : s102.mem.read8 = s.mem.read8 := by rw [m101]
  exact ⟨_,
    h102,
    p101,
    b102,
    x101⟩

end Lantern.Proofs.ARM64.StoreCopy

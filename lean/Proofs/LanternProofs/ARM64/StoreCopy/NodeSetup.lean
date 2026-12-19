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
def nodesetupLog (e : Env) (a : Args) : List Event := [
    ev e 46 (rd (a.store+264) 8),
    ev e 47,
    ev e 48 (rd (a.store+272) 8),
    ev e 49]


theorem runNodeSetup (ha : admitted e m a) (he : Entry m a)
    (read : Unchanged m a s.mem.read8)
    (h : Ready e 46 s)
    (g0 : get s 0 = addr (a.store))
    (g2 : get s 2 = addr (a.out))
    (g5 : get s 5 = addr (a.validators))
    (g6 : get s 6 = addr (offsetOf a))
    (g8 : get s 8 = addr (nodeStride a.preset))
    (g7 : get s 7 = addr (a.out+2224)) :
    ∃ t, Ready e 50 t ∧
      Segment e s t (nodesetupLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.store) ∧
      get t 2 = addr (a.out) ∧
      get t 5 = addr (a.validators) ∧
      get t 6 = addr (offsetOf a) ∧
      get t 8 = addr (nodeStride a.preset) ∧
      get t 7 = addr (a.out+2224) ∧
      get t 1 = addr (blocksAt a) ∧
      get t 3 = addr (live a) := by
  let s46 := s
  have h46 : Ready e 46 s46 := h
  have b46 : s46.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s47,h47,p46,x46,r46,m46⟩ := readAt ha h46 (by decide) 1 0 264 (by decide) rfl
    (inRead ha h46 (storeSpan he (off:=264) (by decide) (by decide)).fit (storeSpan he (off:=264) (by decide) (by decide)).rd)
    (by rw [g0];apply plusAddr (y:=264);omega) (a.blockOffset) (by rw [b46];exact (read.read he (by omega) (by have := bounds he;omega)).trans he.blockOffset)
  have b47 : s47.mem.read8 = s.mem.read8 := by rw [m46]
  have cpu47 : e.prog.evalInst (.addSubShift .W64 .ADD (r 1) (r 0) (r 1) .LSL 0) s47 = (put s47 1 (addr (blocksAt a))).advancePC := by
    change e.prog.evalInst (regOp .ADD (r 1) (r 0) (r 1)) s47 = _
    rw [addRegStep,r46 0 (by decide) (by decide),g0,x46]
    exact congrArg (fun w => (put s47 1 w).advancePC) (plusAddr _ _ _ rfl)
  obtain ⟨s48,h48,p47,x47,r47,m47⟩ := register ha h47 (by decide)
    (op:=.addSubShift .W64 .ADD (r 1) (r 0) (r 1) .LSL 0) rfl rfl rfl 1 (by decide) _ cpu47 [] (Event.mk.injEq .. |>.mpr ⟨h47.pc,h47.sp,rfl,rfl⟩)
  have b48 : s48.mem.read8 = s.mem.read8 := by rw [m47];exact b47
  obtain ⟨s49,h49,p48,x48,r48,m48⟩ := readAt ha h48 (by decide) 4 0 272 (by decide) rfl
    (inRead ha h48 (storeSpan he (off:=272) (by decide) (by decide)).fit (storeSpan he (off:=272) (by decide) (by decide)).rd)
    (by rw [r47 0 (by decide) (by decide),r46 0 (by decide) (by decide),g0];apply plusAddr (y:=272);omega) (a.blocks) (by rw [b48];exact (read.read he (by omega) (by have := bounds he;omega)).trans he.blocks)
  have b49 : s49.mem.read8 = s.mem.read8 := by rw [m48];exact b48
  have cpu49 : e.prog.evalInst (.dataProc3 .W64 .MADD (r 3) (r 4) (r 8) .xzr) s49 = (put s49 3 (addr (live a))).advancePC := by
    change (put s49 3 (0#64 + get s49 4 * get s49 8)).advancePC = _
    rw [BitVec.zero_add,x48,r48 8 (by decide) (by decide),r47 8 (by decide) (by decide),r46 8 (by decide) (by decide),g8,← BitVec.ofNat_mul];rfl
  obtain ⟨s50,h50,p49,x49,r49,m49⟩ := register ha h49 (by decide)
    (op:=.dataProc3 .W64 .MADD (r 3) (r 4) (r 8) .xzr) rfl rfl rfl 3 (by decide) _ cpu49 [] (Event.mk.injEq .. |>.mpr ⟨h49.pc,h49.sp,rfl,rfl⟩)
  have b50 : s50.mem.read8 = s.mem.read8 := by rw [m49];exact b49
  exact ⟨_,
    h50,
    (((p46.join p47).join p48).join p49),
    b50,
    (by rw [r49 0 (by decide) (by decide), r48 0 (by decide) (by decide), r47 0 (by decide) (by decide), r46 0 (by decide) (by decide), g0]),
    (by rw [r49 2 (by decide) (by decide), r48 2 (by decide) (by decide), r47 2 (by decide) (by decide), r46 2 (by decide) (by decide), g2]),
    (by rw [r49 5 (by decide) (by decide), r48 5 (by decide) (by decide), r47 5 (by decide) (by decide), r46 5 (by decide) (by decide), g5]),
    (by rw [r49 6 (by decide) (by decide), r48 6 (by decide) (by decide), r47 6 (by decide) (by decide), r46 6 (by decide) (by decide), g6]),
    (by rw [r49 8 (by decide) (by decide), r48 8 (by decide) (by decide), r47 8 (by decide) (by decide), r46 8 (by decide) (by decide), g8]),
    (by rw [r49 7 (by decide) (by decide), r48 7 (by decide) (by decide), r47 7 (by decide) (by decide), r46 7 (by decide) (by decide), g7]),
    (by rw [r49 1 (by decide) (by decide), r48 1 (by decide) (by decide), x47]),
    x49⟩

end Lantern.Proofs.ARM64.StoreCopy

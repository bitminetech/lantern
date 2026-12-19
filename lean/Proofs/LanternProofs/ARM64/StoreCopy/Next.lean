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
def nextLog (e : Env) (_a : Args) (_idx : Nat) : List Event := [
    ev e 98,
    ev e 99,
    ev e 100]


theorem runNext (ha : admitted e m a) (he : Entry m a)
    (_en : sufficient a)
    (hi : idx < a.validators)
    (h : Ready e 98 s)
    (g5 : get s 5 = addr (a.validators - idx))
    (g7 : get s 7 = addr (cell a idx))
    (g4 : get s 4 = addr (2^64-1)) :
    ∃ t, Ready e (if idx+1 < a.validators then 94 else 101) t ∧
      Segment e s t (nextLog e a idx) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 5 = addr (a.validators-(idx+1)) ∧
      get t 7 = addr (cell a (idx+1)) ∧
      get t 4 = addr (2^64-1) := by
  let s98 := s
  have h98 : Ready e 98 s98 := h
  have b98 : s98.mem.read8 = s.mem.read8 := rfl
  have cpu98 : e.prog.evalInst (immOp .ADD 7 7 0x20) s98 = (put s98 7 (addr (cell a (idx+1)))).advancePC := by
    rw [Lantern.ARM64.ForkDataRoot.addImm,g7];exact congrArg (fun w => (put s98 7 w).advancePC) (plusAddr _ 32 _ (by unfold cell StoreSize.validatorStride;omega))
  obtain ⟨s99,h99,p98,x98,r98,m98⟩ := register ha h98 (by decide)
    (op:=immOp .ADD 7 7 0x20) rfl rfl rfl 7 (by decide) _ cpu98 [] (Event.mk.injEq .. |>.mpr ⟨h98.pc,h98.sp,rfl,rfl⟩)
  have b99 : s99.mem.read8 = s.mem.read8 := by rw [m98]
  have cpu99 : e.prog.evalInst (immOp .SUB 5 5 0x1) s99 = (put s99 5 (addr (a.validators-(idx+1)))).advancePC := by
    have step : e.prog.evalInst (immOp .SUB 5 5 1) s99 = (put s99 5 (get s99 5 - 1)).advancePC := by
      change (put s99 5 (AddWithCarry64 (get s99 5) (~~~1) true).1).advancePC = _
      rw [subResult]
    rw [step,r98 5 (by decide) (by decide),g5,decLeft hi]
  obtain ⟨s100,h100,p99,x99,r99,m99⟩ := register ha h99 (by decide)
    (op:=immOp .SUB 5 5 0x1) rfl rfl rfl 5 (by decide) _ cpu99 [] (Event.mk.injEq .. |>.mpr ⟨h99.pc,h99.sp,rfl,rfl⟩)
  have b100 : s100.mem.read8 = s.mem.read8 := by rw [m99];exact b99
  obtain ⟨s101,h101,p100,m100,r100⟩ := cbnz ha h100 (by decide) (j:=94) 5 (-24)
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (idx+1 < a.validators)
    (by rw [x99];exact nonzero hi (by have := bounds he;omega))
  have b101 : s101.mem.read8 = s.mem.read8 := by rw [m100];exact b100
  exact ⟨_,
    h101,
    ((p98.join p99).join p100),
    b101,
    (by rw [r100 5, x99]),
    (by rw [r100 7, r99 7 (by decide) (by decide), x98]),
    (by rw [r100 4, r99 4 (by decide) (by decide), r98 4 (by decide) (by decide), g4])⟩

end Lantern.Proofs.ARM64.StoreCopy

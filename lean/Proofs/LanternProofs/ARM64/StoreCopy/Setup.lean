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
def setupLog (e : Env) (_a : Args) : List Event := [
    ev e 21,
    ev e 22,
    ev e 23]


theorem runSetup (ha : admitted e m a) (_he : Entry m a)
    (h : Ready e 21 s)
    (g0 : get s 0 = addr (a.store))
    (g2 : get s 2 = addr (a.out))
    (g5 : get s 5 = addr (a.validators))
    (g6 : get s 6 = addr (offsetOf a))
    (g8 : get s 8 = addr (nodeStride a.preset)) :
    ∃ t, Ready e 24 t ∧
      Segment e s t (setupLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.store) ∧
      get t 2 = addr (a.out) ∧
      get t 5 = addr (a.validators) ∧
      get t 6 = addr (offsetOf a) ∧
      get t 8 = addr (nodeStride a.preset) ∧
      get t 7 = addr (a.out+8) ∧
      get t 1 = addr (a.store+8) ∧
      get t 3 = addr (2216) := by
  let s21 := s
  have h21 : Ready e 21 s21 := h
  have b21 : s21.mem.read8 = s.mem.read8 := rfl
  have cpu21 : e.prog.evalInst (immOp .ADD 1 0 0x8) s21 = (put s21 1 (addr (a.store+8))).advancePC := by
    rw [Lantern.ARM64.ForkDataRoot.addImm,g0];exact congrArg (fun w => (put s21 1 w).advancePC) (plusAddr _ 8 _ rfl)
  obtain ⟨s22,h22,p21,x21,r21,m21⟩ := register ha h21 (by decide)
    (op:=immOp .ADD 1 0 0x8) rfl rfl rfl 1 (by decide) _ cpu21 [] (Event.mk.injEq .. |>.mpr ⟨h21.pc,h21.sp,rfl,rfl⟩)
  have b22 : s22.mem.read8 = s.mem.read8 := by rw [m21]
  have cpu22 : e.prog.evalInst (immOp .ADD 7 2 0x8) s22 = (put s22 7 (addr (a.out+8))).advancePC := by
    rw [Lantern.ARM64.ForkDataRoot.addImm,r21 2 (by decide) (by decide),g2];exact congrArg (fun w => (put s22 7 w).advancePC) (plusAddr _ 8 _ rfl)
  obtain ⟨s23,h23,p22,x22,r22,m22⟩ := register ha h22 (by decide)
    (op:=immOp .ADD 7 2 0x8) rfl rfl rfl 7 (by decide) _ cpu22 [] (Event.mk.injEq .. |>.mpr ⟨h22.pc,h22.sp,rfl,rfl⟩)
  have b23 : s23.mem.read8 = s.mem.read8 := by rw [m22];exact b22
  have cpu23 : e.prog.evalInst (movZ 3 0x8a8) s23 = (put s23 3 (addr (2216))).advancePC := by
    rw [movZStep];rfl
  obtain ⟨s24,h24,p23,x23,r23,m23⟩ := register ha h23 (by decide)
    (op:=movZ 3 0x8a8) rfl rfl rfl 3 (by decide) _ cpu23 [] (Event.mk.injEq .. |>.mpr ⟨h23.pc,h23.sp,rfl,rfl⟩)
  have b24 : s24.mem.read8 = s.mem.read8 := by rw [m23];exact b23
  exact ⟨_,
    h24,
    ((p21.join p22).join p23),
    b24,
    (by rw [r23 0 (by decide) (by decide), r22 0 (by decide) (by decide), r21 0 (by decide) (by decide), g0]),
    (by rw [r23 2 (by decide) (by decide), r22 2 (by decide) (by decide), r21 2 (by decide) (by decide), g2]),
    (by rw [r23 5 (by decide) (by decide), r22 5 (by decide) (by decide), r21 5 (by decide) (by decide), g5]),
    (by rw [r23 6 (by decide) (by decide), r22 6 (by decide) (by decide), r21 6 (by decide) (by decide), g6]),
    (by rw [r23 8 (by decide) (by decide), r22 8 (by decide) (by decide), r21 8 (by decide) (by decide), g8]),
    (by rw [r23 7 (by decide) (by decide), x22]),
    (by rw [r23 1 (by decide) (by decide), r22 1 (by decide) (by decide), x21]),
    x23⟩

end Lantern.Proofs.ARM64.StoreCopy

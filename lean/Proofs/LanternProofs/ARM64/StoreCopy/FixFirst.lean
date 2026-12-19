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
def fixfirstLog (e : Env) (a : Args) : List Event := [
    ev e 42,
    ev e 43 (wr (a.out+264) 8)]


theorem runFixFirst (ha : admitted e m a) (he : Entry m a)
    (en : sufficient a)
    (h : Ready e 42 s)
    (g0 : get s 0 = addr (a.store))
    (g2 : get s 2 = addr (a.out))
    (g5 : get s 5 = addr (a.validators))
    (g6 : get s 6 = addr (offsetOf a))
    (g8 : get s 8 = addr (nodeStride a.preset))
    (g7 : get s 7 = addr (a.out+2224)) :
    ∃ t, Ready e 44 t ∧
      Segment e s t (fixfirstLog e a) ∧
      Wrote s.mem.read8 t.mem.read8 (a.out+264) 8 (2224) ∧
      get t 0 = addr (a.store) ∧
      get t 2 = addr (a.out) ∧
      get t 5 = addr (a.validators) ∧
      get t 6 = addr (offsetOf a) ∧
      get t 8 = addr (nodeStride a.preset) ∧
      get t 7 = addr (a.out+2224) := by
  let s42 := s
  have h42 : Ready e 42 s42 := h
  have b42 : s42.mem.read8 = s.mem.read8 := rfl
  have cpu42 : e.prog.evalInst (movZ 4 0x8b0) s42 = (put s42 4 (addr (2224))).advancePC := by
    rw [movZStep];rfl
  obtain ⟨s43,h43,p42,x42,r42,m42⟩ := register ha h42 (by decide)
    (op:=movZ 4 0x8b0) rfl rfl rfl 4 (by decide) _ cpu42 [] (Event.mk.injEq .. |>.mpr ⟨h42.pc,h42.sp,rfl,rfl⟩)
  have b43 : s43.mem.read8 = s.mem.read8 := by rw [m42]
  obtain ⟨s44,h44,p43,wr43,r43⟩ := publish ha h43 (by decide)
    (outSpan he en (off:=264) (by decide) (by decide) (by decide)).fit (outSpan he en (off:=264) (by decide) (by decide) (by decide)).wr 4 2 264 rfl
    (by rw [r42 2 (by decide) (by decide),g2];apply plusAddr (y:=264);omega) (v:=2224) (by decide) (by rw [ite_eq_right (by decide)];exact x42)
  rw [b43] at wr43
  have b44 := wr43
  exact ⟨_,
    h44,
    (p42.join p43),
    b44,
    (by rw [r43 0, r42 0 (by decide) (by decide), g0]),
    (by rw [r43 2, r42 2 (by decide) (by decide), g2]),
    (by rw [r43 5, r42 5 (by decide) (by decide), g5]),
    (by rw [r43 6, r42 6 (by decide) (by decide), g6]),
    (by rw [r43 8, r42 8 (by decide) (by decide), g8]),
    (by rw [r43 7, r42 7 (by decide) (by decide), g7])⟩

end Lantern.Proofs.ARM64.StoreCopy

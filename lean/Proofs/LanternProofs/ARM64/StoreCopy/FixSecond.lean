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
def fixsecondLog (e : Env) (a : Args) : List Event := [
    ev e 44 (wr (a.out+280) 8)]


theorem runFixSecond (ha : admitted e m a) (he : Entry m a)
    (en : sufficient a)
    (h : Ready e 44 s)
    (g0 : get s 0 = addr (a.store))
    (g2 : get s 2 = addr (a.out))
    (g5 : get s 5 = addr (a.validators))
    (g6 : get s 6 = addr (offsetOf a))
    (g8 : get s 8 = addr (nodeStride a.preset))
    (g7 : get s 7 = addr (a.out+2224)) :
    ∃ t, Ready e 45 t ∧
      Segment e s t (fixsecondLog e a) ∧
      Wrote s.mem.read8 t.mem.read8 (a.out+280) 8 (offsetOf a) ∧
      get t 0 = addr (a.store) ∧
      get t 2 = addr (a.out) ∧
      get t 5 = addr (a.validators) ∧
      get t 6 = addr (offsetOf a) ∧
      get t 8 = addr (nodeStride a.preset) ∧
      get t 7 = addr (a.out+2224) := by
  let s44 := s
  have h44 : Ready e 44 s44 := h
  have b44 : s44.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s45,h45,p44,wr44,r44⟩ := publish ha h44 (by decide)
    (outSpan he en (off:=280) (by decide) (by decide) (by decide)).fit (outSpan he en (off:=280) (by decide) (by decide) (by decide)).wr 6 2 280 rfl
    (by rw [g2];apply plusAddr (y:=280);omega) (v:=offsetOf a) (by have := enough en;have := bounds he;unfold offsetOf;omega) (by rw [ite_eq_right (by decide)];exact g6)
  rw [b44] at wr44
  have b45 := wr44
  exact ⟨_,
    h45,
    p44,
    b45,
    (by rw [r44 0, g0]),
    (by rw [r44 2, g2]),
    (by rw [r44 5, g5]),
    (by rw [r44 6, g6]),
    (by rw [r44 8, g8]),
    (by rw [r44 7, g7])⟩

end Lantern.Proofs.ARM64.StoreCopy

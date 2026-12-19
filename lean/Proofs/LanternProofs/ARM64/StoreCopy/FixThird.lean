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
def fixthirdLog (e : Env) (a : Args) : List Event := [
    ev e 45 (wr (a.out+288) 8)]


theorem runFixThird (ha : admitted e m a) (he : Entry m a)
    (en : sufficient a)
    (h : Ready e 45 s)
    (g0 : get s 0 = addr (a.store))
    (g2 : get s 2 = addr (a.out))
    (g5 : get s 5 = addr (a.validators))
    (g6 : get s 6 = addr (offsetOf a))
    (g8 : get s 8 = addr (nodeStride a.preset))
    (g7 : get s 7 = addr (a.out+2224)) :
    ∃ t, Ready e 46 t ∧
      Segment e s t (fixthirdLog e a) ∧
      Wrote s.mem.read8 t.mem.read8 (a.out+288) 8 (a.validators) ∧
      get t 0 = addr (a.store) ∧
      get t 2 = addr (a.out) ∧
      get t 5 = addr (a.validators) ∧
      get t 6 = addr (offsetOf a) ∧
      get t 8 = addr (nodeStride a.preset) ∧
      get t 7 = addr (a.out+2224) := by
  let s45 := s
  have h45 : Ready e 45 s45 := h
  have b45 : s45.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s46,h46,p45,wr45,r45⟩ := publish ha h45 (by decide)
    (outSpan he en (off:=288) (by decide) (by decide) (by decide)).fit (outSpan he en (off:=288) (by decide) (by decide) (by decide)).wr 5 2 288 rfl
    (by rw [g2];apply plusAddr (y:=288);omega) (v:=a.validators) (by have := bounds he;omega) (by rw [ite_eq_right (by decide)];exact g5)
  rw [b45] at wr45
  have b46 := wr45
  exact ⟨_,
    h46,
    p45,
    b46,
    (by rw [r45 0, g0]),
    (by rw [r45 2, g2]),
    (by rw [r45 5, g5]),
    (by rw [r45 6, g6]),
    (by rw [r45 8, g8]),
    (by rw [r45 7, g7])⟩

end Lantern.Proofs.ARM64.StoreCopy

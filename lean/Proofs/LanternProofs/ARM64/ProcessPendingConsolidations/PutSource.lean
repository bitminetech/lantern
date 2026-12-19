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
def putsourceLog (e : Env) (a : Args) (j : Nat) : List Event := [
    ev e 56 (wr (ticket a j) 8)]


theorem runPutSource (ha : admitted e m a) (he : Entry m a)
    (hj : j < a.count)
    (h : Ready e 56 s)
    (g0 : get s 0 = addr (ticket a j))
    (g1 : get s 1 = addr (ticket a idx))
    (g2 : get s 2 = addr (a.count - idx))
    (g3 : get s 3 = addr (a.out))
    (g8 : get s 8 = addr (src a idx)) :
    ∃ t, Ready e 57 t ∧
      Segment e s t (putsourceLog e a j) ∧
      Wrote s.mem.read8 t.mem.read8 (ticket a j) 8 (src a idx) ∧
      get t 0 = addr (ticket a j) ∧
      get t 1 = addr (ticket a idx) ∧
      get t 2 = addr (a.count - idx) ∧
      get t 3 = addr (a.out) := by
  let s56 := s
  have h56 : Ready e 56 s56 := h
  have b56 : s56.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s57,h57,p56,wr56,r56⟩ := publish ha h56 (by decide)
    (copySpan he hj (off:=0) (by decide)).fit (copySpan he hj (off:=0) (by decide)).wr 8 0 0 rfl
    (by rw [g0];exact BitVec.add_zero _) (v:=src a idx) (srcLt ..) (by rw [ite_eq_right (by decide)];exact g8)
  rw [b56] at wr56
  have b57 := wr56
  exact ⟨_,
    h57,
    p56,
    b57,
    (by rw [r56 0, g0]),
    (by rw [r56 1, g1]),
    (by rw [r56 2, g2]),
    (by rw [r56 3, g3])⟩

end Lantern.Proofs.ARM64.ProcessPendingConsolidations

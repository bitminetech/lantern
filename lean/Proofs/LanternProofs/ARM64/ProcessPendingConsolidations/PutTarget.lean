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
def puttargetLog (e : Env) (a : Args) (j : Nat) : List Event := [
    ev e 58 (wr (ticket a j+8) 8)]


theorem runPutTarget (ha : admitted e m a) (he : Entry m a)
    (hj : j < a.count)
    (h : Ready e 58 s)
    (g0 : get s 0 = addr (ticket a j))
    (g1 : get s 1 = addr (ticket a idx))
    (g2 : get s 2 = addr (a.count - idx))
    (g3 : get s 3 = addr (a.out))
    (g8 : get s 8 = addr (dst a idx)) :
    ∃ t, Ready e 59 t ∧
      Segment e s t (puttargetLog e a j) ∧
      Wrote s.mem.read8 t.mem.read8 (ticket a j+8) 8 (dst a idx) ∧
      get t 0 = addr (ticket a j) ∧
      get t 1 = addr (ticket a idx) ∧
      get t 2 = addr (a.count - idx) ∧
      get t 3 = addr (a.out) := by
  let s58 := s
  have h58 : Ready e 58 s58 := h
  have b58 : s58.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s59,h59,p58,wr58,r58⟩ := publish ha h58 (by decide)
    (copySpan he hj (off:=8) (by decide)).fit (copySpan he hj (off:=8) (by decide)).wr 8 0 8 rfl
    (by rw [g0];exact (BitVec.ofNat_add (ticket a j) 8).symm) (v:=dst a idx) (dstLt ..) (by rw [ite_eq_right (by decide)];exact g8)
  rw [b58] at wr58
  have b59 := wr58
  exact ⟨_,
    h59,
    p58,
    b59,
    (by rw [r58 0, g0]),
    (by rw [r58 1, g1]),
    (by rw [r58 2, g2]),
    (by rw [r58 3, g3])⟩

end Lantern.Proofs.ARM64.ProcessPendingConsolidations

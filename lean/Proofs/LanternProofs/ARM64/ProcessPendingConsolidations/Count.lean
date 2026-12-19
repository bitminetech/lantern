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
def countLog (e : Env) (a : Args) : List Event := [
    ev e 51 (wr (queueField a+8) 8)]


theorem runCount (ha : admitted e m a) (he : Entry m a)
    (h : Ready e 51 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (ticket a idx))
    (g2 : get s 2 = addr (a.count - idx))
    (g3 : get s 3 = addr (a.out))
    (g4 : get s 4 = addr (following a))
    (g11 : get s 11 = addr (queueField a))
    (g10 : get s 10 = addr (field a)) :
    ∃ t, Ready e 52 t ∧
      Segment e s t (countLog e a) ∧
      Wrote s.mem.read8 t.mem.read8 (queueField a+8) 8 (a.count - idx) ∧
      get t 0 = addr (a.state) ∧
      get t 1 = addr (ticket a idx) ∧
      get t 2 = addr (a.count - idx) ∧
      get t 3 = addr (a.out) ∧
      get t 4 = addr (following a) ∧
      get t 11 = addr (queueField a) ∧
      get t 10 = addr (field a) := by
  let s51 := s
  have h51 : Ready e 51 s51 := h
  have b51 : s51.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s52,h52,p51,wr51,r51⟩ := publish ha h51 (by decide)
    (countSpan he).fit (countSpan he).wr 2 11 8 rfl
    (by rw [g11];exact (BitVec.ofNat_add (queueField a) 8).symm) (v:=a.count - idx) (remainingLt he _) (by rw [ite_eq_right (by decide)];exact g2)
  rw [b51] at wr51
  have b52 := wr51
  exact ⟨_,
    h52,
    p51,
    b52,
    (by rw [r51 0, g0]),
    (by rw [r51 1, g1]),
    (by rw [r51 2, g2]),
    (by rw [r51 3, g3]),
    (by rw [r51 4, g4]),
    (by rw [r51 11, g11]),
    (by rw [r51 10, g10])⟩

end Lantern.Proofs.ARM64.ProcessPendingConsolidations

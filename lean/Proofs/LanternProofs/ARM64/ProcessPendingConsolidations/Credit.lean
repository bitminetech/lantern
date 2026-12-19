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
def creditLog (e : Env) (a : Args) (idx : Nat) : List Event := [
    ev e 41 (wr (cell a (dst a idx)) 8)]


theorem runCredit (ha : admitted e m a) (he : Entry m a)
    (hi : idx < a.count)
    (small : credit a idx xs < 2^64)
    (h : Ready e 41 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (ticket a idx))
    (g2 : get s 2 = addr (a.count - idx))
    (g3 : get s 3 = addr (a.out))
    (g4 : get s 4 = addr (following a))
    (g11 : get s 11 = addr (queueField a))
    (g10 : get s 10 = addr (field a))
    (g7 : get s 7 = addr (cell a (src a idx)))
    (g5 : get s 5 = addr (cell a (dst a idx)))
    (g8 : get s 8 = addr (moved a idx xs))
    (g6 : get s 6 = addr (credit a idx xs)) :
    ∃ t, Ready e 42 t ∧
      Segment e s t (creditLog e a idx) ∧
      Wrote s.mem.read8 t.mem.read8 (cell a (dst a idx)) 8 (credit a idx xs) ∧
      get t 0 = addr (a.state) ∧
      get t 1 = addr (ticket a idx) ∧
      get t 2 = addr (a.count - idx) ∧
      get t 3 = addr (a.out) ∧
      get t 4 = addr (following a) ∧
      get t 11 = addr (queueField a) ∧
      get t 10 = addr (field a) ∧
      get t 7 = addr (cell a (src a idx)) ∧
      get t 5 = addr (cell a (dst a idx)) ∧
      get t 8 = addr (moved a idx xs) := by
  let s41 := s
  have h41 : Ready e 41 s41 := h
  have b41 : s41.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s42,h42,p41,wr41,r41⟩ := publish ha h41 (by decide)
    (cellSpan he (he.indices idx hi).2).fit (cellSpan he (he.indices idx hi).2).wr 6 5 0 rfl
    (by rw [g5];exact BitVec.add_zero _) (v:=credit a idx xs) small (by rw [ite_eq_right (by decide)];exact g6)
  rw [b41] at wr41
  have b42 := wr41
  exact ⟨_,
    h42,
    p41,
    b42,
    (by rw [r41 0, g0]),
    (by rw [r41 1, g1]),
    (by rw [r41 2, g2]),
    (by rw [r41 3, g3]),
    (by rw [r41 4, g4]),
    (by rw [r41 11, g11]),
    (by rw [r41 10, g10]),
    (by rw [r41 7, g7]),
    (by rw [r41 5, g5]),
    (by rw [r41 8, g8])⟩

end Lantern.Proofs.ARM64.ProcessPendingConsolidations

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
def debitLog (e : Env) (a : Args) (idx : Nat) : List Event := [
    ev e 44 (wr (cell a (src a idx)) 8)]


theorem runDebit (ha : admitted e m a) (he : Entry m a)
    (hi : idx < a.count)
    (h : Ready e 44 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (ticket a idx))
    (g2 : get s 2 = addr (a.count - idx))
    (g3 : get s 3 = addr (a.out))
    (g4 : get s 4 = addr (following a))
    (g11 : get s 11 = addr (queueField a))
    (g10 : get s 10 = addr (field a))
    (g7 : get s 7 = addr (cell a (src a idx)))
    (_g5 : get s 5 = addr (cell a (dst a idx)))
    (_g8 : get s 8 = addr (moved a idx xs))
    (g6 : get s 6 = addr (debit a idx xs)) :
    ∃ t, Ready e 45 t ∧
      Segment e s t (debitLog e a idx) ∧
      Wrote s.mem.read8 t.mem.read8 (cell a (src a idx)) 8 (debit a idx xs) ∧
      get t 0 = addr (a.state) ∧
      get t 1 = addr (ticket a idx) ∧
      get t 2 = addr (a.count - idx) ∧
      get t 3 = addr (a.out) ∧
      get t 4 = addr (following a) ∧
      get t 11 = addr (queueField a) ∧
      get t 10 = addr (field a) := by
  let s44 := s
  have h44 : Ready e 44 s44 := h
  have b44 : s44.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s45,h45,p44,wr44,r44⟩ := publish ha h44 (by decide)
    (cellSpan he (he.indices idx hi).1).fit (cellSpan he (he.indices idx hi).1).wr 6 7 0 rfl
    (by rw [g7];exact BitVec.add_zero _) (v:=debit a idx xs) (debitLt ..) (by rw [ite_eq_right (by decide)];exact g6)
  rw [b44] at wr44
  have b45 := wr44
  exact ⟨_,
    h45,
    p44,
    b45,
    (by rw [r44 0, g0]),
    (by rw [r44 1, g1]),
    (by rw [r44 2, g2]),
    (by rw [r44 3, g3]),
    (by rw [r44 4, g4]),
    (by rw [r44 11, g11]),
    (by rw [r44 10, g10])⟩

end Lantern.Proofs.ARM64.ProcessPendingConsolidations

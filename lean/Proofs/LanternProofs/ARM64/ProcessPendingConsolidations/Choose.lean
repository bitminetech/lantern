import LanternProofs.ConsolidationsSchedule
import LanternProofs.ConsolidationsFold
import LanternProofs.ARM64.ProcessPendingConsolidations.Logs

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

variable {path : Tape}

theorem chooseAmount (ha : admitted e m a) (he : Entry m a)
    (read : Progress m a s.mem.read8 xs) (hi : idx < a.count)
    (h : Ready e 26 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (ticket a idx))
    (g2 : get s 2 = addr (a.count - idx))
    (g3 : get s 3 = addr (a.out))
    (g4 : get s 4 = addr (following a))
    (g11 : get s 11 = addr (queueField a))
    (g10 : get s 10 = addr (field a))
    (g7 : get s 7 = addr (src a idx))
    (g8 : get s 8 = addr (record a (src a idx)))
    (g5 : get s 5 = addr (dst a idx)) :
    ∃ t, Ready e 37 t ∧
      Segment e s t (eventsLog e a (Lantern.Proofs.ProcessPendingConsolidations.choose a idx xs)) ∧
      t.mem.read8 = s.mem.read8 ∧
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
  obtain ⟨s1,h1,p1,b1,v1_0,v1_1,v1_2,v1_3,v1_4,v1_11,v1_10,v1_7,v1_5,v1_6,v1_8⟩ := runAmount ha he read hi h g0 g1 g2 g3 g4 g11 g10 g7 g8 g5
  unfold Lantern.Proofs.ProcessPendingConsolidations.choose
  by_cases c1 : effective a idx ≤ bal xs (src a idx)
  · rw [ite_eq_left c1] at h1
    rw [ite_eq_left c1,moved,Nat.min_eq_right c1]
    exact ⟨s1,h1,p1,by rw [b1],v1_0,v1_1,v1_2,v1_3,v1_4,v1_11,v1_10,v1_7,v1_5,v1_8⟩
  rw [ite_eq_right c1] at h1
  obtain ⟨s2,h2,p2,b2,v2_0,v2_1,v2_2,v2_3,v2_4,v2_11,v2_10,v2_7,v2_5,v2_6,v2_8⟩ := runLower ha he h1 v1_0 v1_1 v1_2 v1_3 v1_4 v1_11 v1_10 v1_7 v1_5 v1_6 v1_8
  rw [ite_eq_right c1,moved,Nat.min_eq_left (by omega)]
  exact ⟨s2,h2,p1.join (p2),by rw [b2,b1],v2_0,v2_1,v2_2,v2_3,v2_4,v2_11,v2_10,v2_7,v2_5,v2_8⟩

end Lantern.Proofs.ARM64.ProcessPendingConsolidations

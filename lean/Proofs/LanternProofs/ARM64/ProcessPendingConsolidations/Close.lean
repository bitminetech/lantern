import LanternProofs.ConsolidationsSchedule
import LanternProofs.ConsolidationsFold
import LanternProofs.ARM64.ProcessPendingConsolidations.Copy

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

theorem closeAll (ha : admitted e m a) (he : Entry m a)
    (read : Progress m a s.mem.read8 xs) (le : idx ≤ a.count)
    (h : Ready e 48 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (ticket a idx))
    (g2 : get s 2 = addr (a.count - idx))
    (g3 : get s 3 = addr (a.out))
    (g4 : get s 4 = addr (following a))
    (g11 : get s 11 = addr (queueField a))
    (g10 : get s 10 = addr (field a)) :
    ∃ t, Ready e 65 t ∧
      Segment e s t (eventsLog e a (Lantern.Proofs.ProcessPendingConsolidations.close a idx)) ∧
      Unchanged m a t.mem.read8 ∧
      Stored a xs t.mem.read8 ∧
      Remaining a idx t.mem.read8 ∧
      HoldsU64 t.mem.read8 a.out 0 ∧
      get t 0 = addr (0) := by
  obtain ⟨s1,h1,p1,b1,v1_0,v1_1,v1_2,v1_3,v1_4,v1_11,v1_10⟩ := runFinish ha he read h g0 g1 g2 g3 g4 g11 g10
  unfold Lantern.Proofs.ProcessPendingConsolidations.close
  by_cases c1 : a.count - idx = a.count
  · rw [ite_eq_left c1] at h1
    rw [ite_eq_left c1]
    obtain ⟨s2,h2,p2,b2,v2_0⟩ := runDone ha he h1 v1_3
    rw [b1] at b2
    have hz : idx = 0 := by omega
    subst idx
    obtain ⟨stored,remq,fr⟩ := Lantern.Proofs.ProcessPendingConsolidations.finish he read.stored (read.remaining he) read.frame b2
    exact ⟨s2,h2,p1.join (p2),fr,stored,remq,⟨b2.value ▸ GetEligibleValidatorIndices.u64At_lt _ _,b2.value⟩,v2_0⟩
  rw [ite_eq_right c1] at h1
  rw [ite_eq_right c1]
  obtain ⟨s2,h2,p2,b2,v2_0,v2_1,v2_2,v2_3,v2_4,v2_11,v2_10⟩ := runCount ha he h1 v1_0 v1_1 v1_2 v1_3 v1_4 v1_11 v1_10
  rw [b1] at b2
  obtain ⟨sh,load⟩ := startShift he read (by omega) le b2
  obtain ⟨s3,h3,p3,b3,v3_0,v3_1,v3_2,v3_3⟩ := runCompact ha he load h2 v2_0 v2_1 v2_2 v2_3 v2_4 v2_11 v2_10
  rw [← b3] at sh
  obtain ⟨s4,h4,p4,b4,xsDone,qDone,output,st⟩ := copyAll (n:=a.count - idx) ha he sh (by omega) h3 v3_0 v3_1 v3_2 v3_3
  exact ⟨s4,h4,p1.join (p2.join (p3.join (p4))),b4,xsDone,qDone,output,st⟩

end Lantern.Proofs.ARM64.ProcessPendingConsolidations

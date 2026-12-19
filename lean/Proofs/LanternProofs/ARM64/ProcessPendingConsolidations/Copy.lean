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

theorem copyAll (ha : admitted e m a) (he : Entry m a)
    (sh : Shifting m a xs k j s.mem.read8) (fuel : k+j+n = a.count)
    (h : Ready e 54 s)
    (g0 : get s 0 = addr (ticket a j))
    (g1 : get s 1 = addr (ticket a (k+j)))
    (g2 : get s 2 = addr (a.count-(k+j)))
    (g3 : get s 3 = addr (a.out)) :
    ∃ t, Ready e 65 t ∧
      Segment e s t (eventsLog e a (shifting n (k+j) j)) ∧
      Unchanged m a t.mem.read8 ∧
      Stored a xs t.mem.read8 ∧
      Remaining a k t.mem.read8 ∧
      HoldsU64 t.mem.read8 a.out 0 ∧
      get t 0 = addr (0) := by
  induction n generalizing j s with
  | zero =>
    obtain ⟨s1,h1,p1,b1,v1_0,v1_1,v1_2,v1_3⟩ := runCopyTest ha he h g0 g1 g2 g3
    rw [ite_eq_left (by omega)] at h1
    obtain ⟨s2,h2,p2,b2,v2_0⟩ := runDone ha he h1 v1_3
    rw [b1] at b2
    obtain ⟨stored,remq,fr⟩ := Lantern.Proofs.ProcessPendingConsolidations.finish he sh.stored (sh.finish he (by omega)) sh.frame b2
    exact ⟨s2,h2,p1.join (p2),fr,stored,remq,⟨b2.value ▸ GetEligibleValidatorIndices.u64At_lt _ _,b2.value⟩,v2_0⟩
  | succ n ih =>
    have hi : k+j < a.count := by omega
    have hj : j < a.count := by omega
    obtain ⟨s1,h1,p1,b1,v1_0,v1_1,v1_2,v1_3⟩ := runCopyTest ha he h g0 g1 g2 g3
    rw [ite_eq_right (by omega)] at h1
    have load : u64At s1.mem.read8 (ticket a (k+j)) = src a (k+j) := by rw [b1];exact (sh.unread _ (Nat.le_refl _) hi).1
    obtain ⟨s2,h2,p2,b2,v2_0,v2_1,v2_2,v2_3,v2_8⟩ := runReadSource ha he load hi h1 v1_0 v1_1 v1_2 v1_3
    obtain ⟨s3,h3,p3,b3,v3_0,v3_1,v3_2,v3_3⟩ := runPutSource ha he hj h2 v2_0 v2_1 v2_2 v2_3 v2_8
    rw [b2,b1] at b3
    obtain ⟨s4,h4,p4,b4,v4_0,v4_1,v4_2,v4_3,v4_8⟩ := runReadTarget ha he (sh.second he hi b3) hi h3 v3_0 v3_1 v3_2 v3_3
    obtain ⟨s5,h5,p5,b5,v5_0,v5_1,v5_2,v5_3⟩ := runPutTarget ha he hj h4 v4_0 v4_1 v4_2 v4_3 v4_8
    obtain ⟨s6,h6,p6,b6,v6_0,v6_1,v6_2,v6_3⟩ := runBump ha he hi h5 v5_0 v5_1 v5_2 v5_3
    rw [b4] at b5
    have nx := sh.push he hi b3 b5
    rw [← b6] at nx
    obtain ⟨s7,h7,p7,b7,xsDone,qDone,output,st⟩ := ih nx (by omega) h6 v6_0 v6_1 v6_2 v6_3
    exact ⟨s7,h7,p1.join (p2.join (p3.join (p4.join (p5.join (p6.join (p7)))))),b7,xsDone,qDone,output,st⟩

end Lantern.Proofs.ARM64.ProcessPendingConsolidations

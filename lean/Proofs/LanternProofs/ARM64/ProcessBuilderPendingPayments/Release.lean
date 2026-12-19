import LanternProofs.ARM64.ProcessBuilderPendingPayments.Copy
import LanternProofs.BuilderPaymentsSchedule
import LanternProofs.BuilderPaymentsRotation
import LanternProofs.ARM64.ProcessBuilderPendingPayments.Rotation

namespace Lantern.Proofs.ARM64.ProcessBuilderPendingPayments

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.ProcessBuilderPendingPayments
open Lantern.Proofs.ProcessBuilderPendingPayments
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

variable {acc : Nat}

variable {path : Tape}

theorem releaseAll (ha : admitted e m a) (he : Entry m a) (en : sufficient a) (ok : total a < 2^64)
    (hpr : Progress m a s.mem.read8 idx) (fuel : idx+n = slots a)
    (h : Ready e (if idx < slots a then 57 else 75) s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (pay a (7 * idx)))
    (g2 : get s 2 = addr (slots a - idx))
    (g3 : get s 3 = addr (a.out))
    (g4 : get s 4 = addr (quorum a))
    (g5 : get s 5 = addr (entryAt a (a.count+(indices a idx).length)))
    (g6 : get s 6 = addr (a.count+(indices a idx).length))
    (g11 : get s 11 = addr (header a)) :
    ∃ t, Ready e 89 t ∧
      Segment e s t (eventsLog e a (releasesAt a n idx)) ∧
      Unchanged m a t.mem.read8 ∧
      Result m a (get t 0).toNat t.mem.read8 := by
  induction n generalizing idx s with
  | zero =>
    rw [ite_eq_right (by omega)] at h
    have eq : idx = slots a := by omega
    subst idx
    obtain ⟨s1,h1,p1,b1,v1_0,v1_3,v1_1⟩ := runCount ha he en h g0 g3 g1 g6 g11
    obtain ⟨s2,h2,p2,b2,v2_0,v2_1,v2_2,v2_3⟩ := runPrepare ha he h1 v1_0 v1_3 v1_1
    have rot := startRotation he en hpr b1
    rw [← b2] at rot
    have ht : Ready e (if 0 < 7*slots a then 80 else 87) s2 := by rw [ite_eq_left (by have := slotBounds a;omega)];exact h2
    obtain ⟨s3,h3,p3,b3,res⟩ := rotateAll ha he en ok rot (Nat.zero_add _) ht v2_0 v2_1 v2_2 v2_3
    exact ⟨s3,h3,p1.join (p2.join (p3)),b3,res⟩
  | succ n ih =>
    have hi : idx < slots a := by omega
    rw [ite_eq_left hi] at h
    rw [releasesAt]
    obtain ⟨s1,h1,p1,b1,v1_0,v1_1,v1_2,v1_3,v1_4,v1_5,v1_6,v1_11⟩ := runWeight ha he (hpr.words _ (by omega)) hi ok h g0 g1 g2 g3 g4 g5 g6 g11
    have pre : Progress m a s1.mem.read8 idx := by rw [b1];exact hpr
    by_cases c1 : weight a idx < quorum a
    · rw [ite_eq_left c1] at h1
      rw [ite_eq_left c1]
      have no : accepted a idx ≠ true := by simp [accepted,Nat.not_le.mpr c1]
      obtain ⟨s2,h2,p2,b2,v2_0,v2_1,v2_2,v2_3,v2_4,v2_5,v2_6,v2_11⟩ := runBump ha he hi h1 v1_0 v1_1 v1_2 v1_3 v1_4 v1_5 v1_6 v1_11
      have nx := pre.skip no
      rw [← b2] at nx
      have eq := excluded no
      rw [← eq] at v2_5
      rw [← eq] at v2_6
      obtain ⟨s3,h3,p3,b3,res⟩ := ih nx (by omega) h2 v2_0 v2_1 v2_2 v2_3 v2_4 v2_5 v2_6 v2_11
      exact ⟨s3,h3,p1.join (p2.join (p3)),b3,res⟩
    rw [ite_eq_right c1] at h1
    rw [ite_eq_right c1,List.cons_append]
    have yes : accepted a idx = true := by simp [accepted,Nat.le_of_not_gt c1]
    obtain ⟨s2,h2,p2,b2,v2_0,v2_1,v2_2,v2_3,v2_4,v2_5,v2_6,v2_11⟩ := copyAll ha he en pre hi yes h1 v1_0 v1_1 v1_2 v1_3 v1_4 v1_5 v1_6 v1_11
    obtain ⟨s3,h3,p3,b3,v3_0,v3_1,v3_2,v3_3,v3_4,v3_5,v3_6,v3_11⟩ := runBump ha he hi h2 v2_0 v2_1 v2_2 v2_3 v2_4 v2_5 v2_6 v2_11
    rw [← b3] at b2
    obtain ⟨s4,h4,p4,b4,res⟩ := ih b2 (by omega) h3 v3_0 v3_1 v3_2 v3_3 v3_4 v3_5 v3_6 v3_11
    rw [show eventsLog e a (.weight idx :: _) = weightLog e a idx ++ eventsLog e a _ from rfl,appLog]
    exact ⟨s4,h4,p1.join (p2.join (p3.join (p4))),b4,res⟩

end Lantern.Proofs.ARM64.ProcessBuilderPendingPayments

import LanternProofs.BuilderPaymentsSchedule
import LanternProofs.BuilderPaymentsRotation
import LanternProofs.ARM64.ProcessBuilderPendingPayments.Traverse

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

theorem route (ha : admitted e m a) (he : Entry m a) {last : EndAt} (sched : Schedule a last path)
    (h : Ready e 0 s) (orig : s.mem.read8 = m)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (a.config))
    (g2 : get s 2 = addr (a.scratch))
    (g3 : get s 3 = addr (a.out)) :
    ∃ t, Ready e (returnAt last) t ∧
      Segment e s t (eventsLog e a (path)) ∧
      Unchanged m a t.mem.read8 ∧
      Result m a (get t 0).toNat t.mem.read8 := by
  cases sched
  unfold routePlan
  obtain ⟨s1,h1,p1,b1,v1_0,v1_3,v1_5,v1_6,v1_11,v1_2⟩ := runRoom ha he orig h g0 g1 g2 g3
  by_cases c1 : room a < 40*slots a
  · rw [ite_eq_left c1] at h1
    have no : ¬sufficient a := by unfold sufficient;omega
    rw [ite_eq_right no,ite_eq_left c1]
    obtain ⟨s2,h2,p2,b2,v2_0⟩ := runShort ha h1
    have o2 : s2.mem.read8 = m := by rw [b2,b1,orig]
    exact ⟨s2,h2,p1.join (p2),fun _ _ => congrFun o2 _,by rw [Result,ite_eq_right no,v2_0];exact ⟨rfl,o2⟩⟩
  rw [ite_eq_right c1] at h1
  rw [ite_eq_right c1]
  have o1 : s1.mem.read8 = m := by rw [b1,orig]
  obtain ⟨s2,h2,p2,b2,v2_0,v2_3,v2_5,v2_6,v2_11,v2_4,v2_10⟩ := runScratch ha he o1 h1 v1_0 v1_3 v1_5 v1_6 v1_11 v1_2
  by_cases c2 : a.capacity < need a
  · rw [ite_eq_left c2] at h2
    have no : ¬sufficient a := by unfold sufficient;omega
    rw [ite_eq_right no,ite_eq_left c2]
    obtain ⟨s3,h3,p3,b3,v3_0⟩ := runShort ha h2
    have o3 : s3.mem.read8 = m := by rw [b3,b2,b1,orig]
    exact ⟨s3,h3,p1.join (p2.join (p3)),fun _ _ => congrFun o3 _,by rw [Result,ite_eq_right no,v3_0];exact ⟨rfl,o3⟩⟩
  rw [ite_eq_right c2] at h2
  have en : sufficient a := by unfold sufficient;omega
  rw [ite_eq_left en,ite_eq_right c2]
  have o2 : s2.mem.read8 = m := by rw [b2,b1,orig]
  obtain ⟨s3,h3,p3,b3,v3_0,v3_3,v3_5,v3_6,v3_11,v3_4,v3_1,v3_2,v3_7⟩ := runInit ha he o2 h2 v2_0 v2_3 v2_5 v2_6 v2_11 v2_4 v2_10
  have o3 : s3.mem.read8 = m := by rw [b3,b2,b1,orig]
  obtain ⟨s4,h4,p4,b4,res⟩ := traverseAll ha he en (Nat.zero_add _) (acc:=0) (by decide) (Nat.zero_add _) o3 h3 v3_0 v3_3 v3_5 v3_6 v3_11 v3_4 v3_1 v3_2 v3_7
  exact ⟨s4,h4,p1.join (p2.join (p3.join (p4))),b4,res⟩

end Lantern.Proofs.ARM64.ProcessBuilderPendingPayments

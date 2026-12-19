import LanternProofs.SlashingPenaltySchedule
import LanternProofs.ARM64.ProcessSlashings.Traverse

namespace Lantern.Proofs.ARM64.ProcessSlashings

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.ProcessSlashings
open Lantern.Proofs.ProcessSlashings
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
variable {acc : Nat} {xs : Array UInt64}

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
  obtain ⟨s1,h1,p1,b1,v1_0,v1_3,v1_10,v1_4⟩ := runScratch ha he orig h g0 g1 g2 g3
  by_cases c1 : a.capacity < need a
  · rw [ite_eq_left c1] at h1
    have no : ¬sufficient a := by unfold sufficient;omega
    rw [ite_eq_right no,ite_eq_left c1]
    obtain ⟨s2,h2,p2,b2,v2_0⟩ := runShort ha h1
    have o2 : s2.mem.read8 = m := by rw [b2,b1,orig]
    exact ⟨s2,h2,p1.join (p2),fun _ _ => congrFun o2 _,by rw [Result,ite_eq_right no,v2_0];exact ⟨rfl,o2⟩⟩
  rw [ite_eq_right c1] at h1
  have en : sufficient a := by unfold sufficient;omega
  rw [ite_eq_left en,ite_eq_right c1]
  have o1 : s1.mem.read8 = m := by rw [b1,orig]
  obtain ⟨s2,h2,p2,b2,v2_0,v2_3,v2_10,v2_4,v2_1,v2_2,v2_7⟩ := runInit ha he o1 h1 v1_0 v1_3 v1_10 v1_4
  have o2 : s2.mem.read8 = m := by rw [b2,b1,orig]
  obtain ⟨s3,h3,p3,b3,res⟩ := traverseAll ha he en (Nat.zero_add _) (acc:=0) (by decide) (Nat.zero_add _) o2 h2 v2_0 v2_3 v2_10 v2_4 v2_1 v2_2 v2_7
  exact ⟨s3,h3,p1.join (p2.join (p3)),b3,res⟩

end Lantern.Proofs.ARM64.ProcessSlashings

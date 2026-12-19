import LanternProofs.SlashingPenaltySchedule
import LanternProofs.ARM64.ProcessSlashings.Payments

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

theorem enterAll (ha : admitted e m a) (he : Entry m a) (en : sufficient a) (ok : safe a)
    (orig : s.mem.read8 = m)
    (h : Ready e 58 s)
    (g0 : get s 0 = addr (a.state))
    (g3 : get s 3 = addr (a.out))
    (g10 : get s 10 = addr (field a))
    (g6 : get s 6 = addr (rate a))
    (g7 : get s 7 = addr (divisor a))
    (g11 : get s 11 = addr (1000000000)) :
    ∃ t, Ready e (returnAt (payEnd a a.validators 0)) t ∧
      Segment e s t (eventsLog e a (enterPlan a)) ∧
      Unchanged m a t.mem.read8 ∧
      Result m a (get t 0).toNat t.mem.read8 := by
  obtain ⟨s1,h1,p1,b1,v1_3,v1_1,v1_4,v1_0,v1_5,v1_6,v1_7,v1_11⟩ := runEnter ha he orig h g0 g3 g10 g6 g7 g11
  have o1 : s1.mem.read8 = m := by rw [b1,orig]
  have pre : Progress m a s1.mem.read8 a.balances := by rw [o1];exact Lantern.Proofs.ProcessSlashings.begin he
  obtain ⟨s2,h2,p2,b2,status,res⟩ := paymentAll ha he ok pre (idx:=0) (Nat.zero_add _) h1 v1_3 v1_1 v1_4 v1_0 v1_5 v1_6 v1_7 v1_11
  exact ⟨s2,h2,p1.join (p2),b2,by rw [status];exact res.result he en ok⟩

theorem forkAll (ha : admitted e m a) (he : Entry m a) (en : sufficient a) (ok : safe a)
    (orig : s.mem.read8 = m)
    (h : Ready e 50 s)
    (g0 : get s 0 = addr (a.state))
    (g3 : get s 3 = addr (a.out))
    (g10 : get s 10 = addr (field a))
    (g7 : get s 7 = addr (stake a))
    (g8 : get s 8 = addr (adjusted a)) :
    ∃ t, Ready e (returnAt (payEnd a a.validators 0)) t ∧
      Segment e s t (eventsLog e a (forkPlan a)) ∧
      Unchanged m a t.mem.read8 ∧
      Result m a (get t 0).toNat t.mem.read8 := by
  unfold forkPlan
  obtain ⟨s1,h1,p1,b1,v1_0,v1_3,v1_10,v1_7,v1_11,v1_6⟩ := runFork ha he h g0 g3 g10 g7 g8
  by_cases c1 : modern a.fork = false
  · rw [ite_eq_left c1] at h1
    rw [ite_eq_left c1]
    have o1 : s1.mem.read8 = m := by rw [b1,orig]
    obtain ⟨s2,h2,p2,b2,res⟩ := enterAll ha he en ok o1 h1 v1_0 v1_3 v1_10 (by simp only [rate,c1,Bool.false_eq_true,↓reduceIte];exact v1_6) (by simp only [divisor,c1,Bool.false_eq_true,↓reduceIte];exact v1_7) v1_11
    exact ⟨s2,h2,p1.join (p2),b2,res⟩
  rw [ite_eq_right c1] at h1
  rw [ite_eq_right c1]
  have later : modern a.fork = true := by simpa using c1
  obtain ⟨s2,h2,p2,b2,v2_0,v2_3,v2_10,v2_11,v2_6,v2_7⟩ := runRate ha he ok later h1 v1_0 v1_3 v1_10 v1_7 v1_11 v1_6
  have o2 : s2.mem.read8 = m := by rw [b2,b1,orig]
  obtain ⟨s3,h3,p3,b3,res⟩ := enterAll ha he en ok o2 h2 v2_0 v2_3 v2_10 (by simp only [rate,later,↓reduceIte];exact v2_6) (by simp only [divisor,later,↓reduceIte];exact v2_7) v2_11
  exact ⟨s3,h3,p1.join (p2.join (p3)),b3,res⟩

theorem multiplyAll (ha : admitted e m a) (he : Entry m a) (en : sufficient a)
    (activeOk : total a < 2^64) (small : raw a < 2^64)
    (orig : s.mem.read8 = m)
    (h : Ready e 43 s)
    (g0 : get s 0 = addr (a.state))
    (g3 : get s 3 = addr (a.out))
    (g10 : get s 10 = addr (field a))
    (g7 : get s 7 = addr (stake a))
    (g8 : get s 8 = addr (raw a)) :
    ∃ t, Ready e (returnAt (scaledEnd a)) t ∧
      Segment e s t (eventsLog e a (multiplyPlan a)) ∧
      Unchanged m a t.mem.read8 ∧
      Result m a (get t 0).toNat t.mem.read8 := by
  unfold multiplyPlan scaledEnd
  obtain ⟨s1,h1,p1,b1,v1_0,v1_3,v1_10,v1_7,v1_8,v1_6⟩ := runMultiply ha he small h g0 g3 g10 g7 g8
  by_cases c1 : 2^64 ≤ scaled a
  · rw [ite_eq_left c1] at h1
    rw [ite_eq_left c1,ite_eq_left c1]
    have bad : ¬safe a := fun h => Nat.not_lt.mpr c1 h.2
    obtain ⟨s2,h2,p2,b2,v2_0⟩ := runInvalid ha he h1 v1_3
    have o1 : s1.mem.read8 = m := by rw [b1,orig]
    rw [o1] at b2
    obtain ⟨fr,res⟩ := overflow he en bad b2
    exact ⟨s2,h2,p1.join (p2),fr,by rw [v2_0];exact res⟩
  rw [ite_eq_right c1] at h1
  rw [ite_eq_right c1,ite_eq_right c1]
  have ok : safe a := ⟨activeOk,by omega⟩
  obtain ⟨s2,h2,p2,b2,v2_0,v2_3,v2_10,v2_7,v2_8⟩ := runCap ha he ok h1 v1_0 v1_3 v1_10 v1_7 v1_8 v1_6
  by_cases c2 : scaled a < stake a
  · rw [ite_eq_left c2] at h2
    rw [ite_eq_left c2]
    have o2 : s2.mem.read8 = m := by rw [b2,b1,orig]
    obtain ⟨s3,h3,p3,b3,res⟩ := forkAll ha he en ok o2 h2 v2_0 v2_3 v2_10 v2_7 (by rw [adjusted,Nat.min_eq_left (Nat.le_of_lt c2)];exact v2_8)
    exact ⟨s3,h3,p1.join (p2.join (p3)),b3,res⟩
  rw [ite_eq_right c2] at h2
  rw [ite_eq_right c2]
  obtain ⟨s3,h3,p3,b3,v3_0,v3_3,v3_10,v3_7,v3_8⟩ := runLimit ha he h2 v2_0 v2_3 v2_10 v2_7
  have o3 : s3.mem.read8 = m := by rw [b3,b2,b1,orig]
  obtain ⟨s4,h4,p4,b4,res⟩ := forkAll ha he en ok o3 h3 v3_0 v3_3 v3_10 v3_7 (by rw [adjusted,Nat.min_eq_right (Nat.le_of_not_gt c2)];exact v3_8)
  exact ⟨s4,h4,p1.join (p2.join (p3.join (p4))),b4,res⟩

end Lantern.Proofs.ARM64.ProcessSlashings

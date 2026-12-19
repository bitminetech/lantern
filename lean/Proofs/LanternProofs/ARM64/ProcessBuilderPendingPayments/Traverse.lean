import LanternProofs.BuilderPaymentsSchedule
import LanternProofs.BuilderPaymentsRotation
import LanternProofs.ARM64.ProcessBuilderPendingPayments.Settle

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

theorem traverseAll (ha : admitted e m a) (he : Entry m a) (en : sufficient a)
    (fuel : idx+n = a.validators) (small : acc < 2^64) (sumEq : acc+sum a n idx = total a)
    (orig : s.mem.read8 = m)
    (h : Ready e 29 s)
    (g0 : get s 0 = addr (a.state))
    (g3 : get s 3 = addr (a.out))
    (g5 : get s 5 = addr (entryAt a a.count))
    (g6 : get s 6 = addr (a.count))
    (g11 : get s 11 = addr (header a))
    (g4 : get s 4 = addr (a.validators - idx))
    (g1 : get s 1 = addr (record a idx))
    (g2 : get s 2 = addr (current a))
    (g7 : get s 7 = addr (acc)) :
    ∃ t, Ready e (returnAt (lastFor a)) t ∧
      Segment e s t (eventsLog e a (scan a n idx acc)) ∧
      Unchanged m a t.mem.read8 ∧
      Result m a (get t 0).toNat t.mem.read8 := by
  induction n generalizing idx acc s with
  | zero =>
    rw [sum,Nat.add_zero] at sumEq
    subst acc
    rw [lastFor,ite_eq_right (Nat.not_le.mpr small)]
    obtain ⟨s1,h1,p1,b1,v1_0,v1_3,v1_5,v1_6,v1_11,v1_4,v1_1,v1_2,v1_7⟩ := runTest ha he h g0 g3 g5 g6 g11 g4 g1 g2 g7
    rw [ite_eq_left (by omega)] at h1
    have o1 : s1.mem.read8 = m := by rw [b1,orig]
    obtain ⟨s2,h2,p2,b2,res⟩ := settleAll ha he en small o1 h1 v1_0 v1_3 v1_5 v1_6 v1_11 v1_7
    exact ⟨s2,h2,p1.join (p2),b2,res⟩
  | succ n ih =>
    have hi : idx < a.validators := by omega
    rw [sum,term] at sumEq
    rw [scan]
    obtain ⟨s1,h1,p1,b1,v1_0,v1_3,v1_5,v1_6,v1_11,v1_4,v1_1,v1_2,v1_7⟩ := runTest ha he h g0 g3 g5 g6 g11 g4 g1 g2 g7
    rw [ite_eq_right (by omega)] at h1
    have o1 : s1.mem.read8 = m := by rw [b1,orig]
    obtain ⟨s2,h2,p2,b2,v2_0,v2_3,v2_5,v2_6,v2_11,v2_4,v2_1,v2_2,v2_7⟩ := runActivation ha he o1 hi h1 v1_0 v1_3 v1_5 v1_6 v1_11 v1_4 v1_1 v1_2 v1_7
    by_cases c2 : current a < (a.activation idx).toNat
    · rw [ite_eq_left c2] at h2
      rw [ite_eq_left c2]
      rw [ite_eq_right (show ¬active a idx by unfold active;omega)] at sumEq
      obtain ⟨s3,h3,p3,b3,v3_0,v3_3,v3_5,v3_6,v3_11,v3_4,v3_1,v3_2,v3_7⟩ := runNext ha he hi h2 v2_0 v2_3 v2_5 v2_6 v2_11 v2_4 v2_1 v2_2 v2_7
      have o3 : s3.mem.read8 = m := by rw [b3,b2,b1,orig]
      obtain ⟨s4,h4,p4,b4,res⟩ := ih (idx:=idx+1) (acc:=acc) (by omega) small (by omega) o3 h3 v3_0 v3_3 v3_5 v3_6 v3_11 v3_4 v3_1 v3_2 v3_7
      exact ⟨s4,h4,p1.join (p2.join (p3.join (p4))),b4,res⟩
    rw [ite_eq_right c2] at h2
    rw [ite_eq_right c2]
    have o2 : s2.mem.read8 = m := by rw [b2,b1,orig]
    obtain ⟨s3,h3,p3,b3,v3_0,v3_3,v3_5,v3_6,v3_11,v3_4,v3_1,v3_2,v3_7⟩ := runExit ha he o2 hi h2 v2_0 v2_3 v2_5 v2_6 v2_11 v2_4 v2_1 v2_2 v2_7
    by_cases c3 : (a.exitEpoch idx).toNat ≤ current a
    · rw [ite_eq_left c3] at h3
      rw [ite_eq_left c3]
      rw [ite_eq_right (show ¬active a idx by unfold active;omega)] at sumEq
      obtain ⟨s4,h4,p4,b4,v4_0,v4_3,v4_5,v4_6,v4_11,v4_4,v4_1,v4_2,v4_7⟩ := runNext ha he hi h3 v3_0 v3_3 v3_5 v3_6 v3_11 v3_4 v3_1 v3_2 v3_7
      have o4 : s4.mem.read8 = m := by rw [b4,b3,b2,b1,orig]
      obtain ⟨s5,h5,p5,b5,res⟩ := ih (idx:=idx+1) (acc:=acc) (by omega) small (by omega) o4 h4 v4_0 v4_3 v4_5 v4_6 v4_11 v4_4 v4_1 v4_2 v4_7
      exact ⟨s5,h5,p1.join (p2.join (p3.join (p4.join (p5)))),b5,res⟩
    rw [ite_eq_right c3] at h3
    rw [ite_eq_right c3]
    rw [ite_eq_left (show active a idx by unfold active;omega)] at sumEq
    have o3 : s3.mem.read8 = m := by rw [b3,b2,b1,orig]
    obtain ⟨s4,h4,p4,b4,v4_0,v4_3,v4_5,v4_6,v4_11,v4_4,v4_1,v4_2,v4_7⟩ := runSum ha he o3 hi small h3 v3_0 v3_3 v3_5 v3_6 v3_11 v3_4 v3_1 v3_2 v3_7
    by_cases c4 : 2^64 ≤ acc+(a.effective idx).toNat
    · rw [ite_eq_left c4] at h4
      rw [ite_eq_left c4]
      have bad : 2^64 ≤ total a := by omega
      rw [lastFor,ite_eq_left bad]
      obtain ⟨s5,h5,p5,b5,v5_0⟩ := runInvalid ha he h4 v4_3
      have o4 : s4.mem.read8 = m := by rw [b4,b3,b2,b1,orig]
      rw [o4] at b5
      obtain ⟨fr,res⟩ := overflow he en bad b5
      exact ⟨s5,h5,p1.join (p2.join (p3.join (p4.join (p5)))),fr,by rw [v5_0];exact res⟩
    rw [ite_eq_right c4] at h4
    rw [ite_eq_right c4]
    obtain ⟨s5,h5,p5,b5,v5_0,v5_3,v5_5,v5_6,v5_11,v5_4,v5_1,v5_2,v5_7⟩ := runNext ha he hi h4 v4_0 v4_3 v4_5 v4_6 v4_11 v4_4 v4_1 v4_2 v4_7
    have o5 : s5.mem.read8 = m := by rw [b5,b4,b3,b2,b1,orig]
    obtain ⟨s6,h6,p6,b6,res⟩ := ih (idx:=idx+1) (acc:=acc+(a.effective idx).toNat) (by omega) (by omega) (by omega) o5 h5 v5_0 v5_3 v5_5 v5_6 v5_11 v5_4 v5_1 v5_2 v5_7
    exact ⟨s6,h6,p1.join (p2.join (p3.join (p4.join (p5.join (p6))))),b6,res⟩

end Lantern.Proofs.ARM64.ProcessBuilderPendingPayments

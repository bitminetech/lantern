import LanternProofs.ARM64.ProcessSlashings.Cost
import LanternProofs.ARM64.ProcessSlashings.Charge
import LanternProofs.SlashingPenaltySchedule
import LanternProofs.ARM64.ProcessSlashings.Checks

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

theorem paymentAll (ha : admitted e m a) (he : Entry m a) (ok : safe a)
    (read : Progress m a s.mem.read8 xs) (fuel : idx+n = a.validators)
    (h : Ready e 67 s)
    (g3 : get s 3 = addr (a.out))
    (g1 : get s 1 = addr (record a idx))
    (g4 : get s 4 = addr (a.validators - idx))
    (g0 : get s 0 = addr (due a))
    (g5 : get s 5 = addr (cell a idx))
    (g6 : get s 6 = addr (rate a))
    (g7 : get s 7 = addr (divisor a))
    (g11 : get s 11 = addr (1000000000)) :
    ∃ t, Ready e (returnAt (payEnd a n idx)) t ∧
      Segment e s t (eventsLog e a (payments a n idx xs)) ∧
      Unchanged m a t.mem.read8 ∧
      get t 0 = addr 0 ∧
      Settled m a idx xs t.mem.read8 := by
  induction n generalizing idx xs s with
  | zero =>
    have eq : idx = a.validators := by omega
    subst idx
    obtain ⟨s1,h1,p1,b1,v1_3,v1_1,v1_4,v1_0,v1_5,v1_6,v1_7,v1_11⟩ := runScan ha he h g3 g1 g4 g0 g5 g6 g7 g11
    rw [ite_eq_left (by omega)] at h1
    have read1 : Progress m a s1.mem.read8 xs := by rw [b1];exact read
    obtain ⟨s2,h2,p2,b2,v2_0⟩ := runDone ha he h1 v1_3
    obtain ⟨fr,pub⟩ := publishResult he read1 b2
    exact ⟨s2,h2,p1.join (p2),fr,v2_0,⟨xs,0,.done xs,pub⟩⟩
  | succ n ih =>
    have hi : idx < a.validators := by omega
    rw [payEnd,payments]
    obtain ⟨s1,h1,p1,b1,v1_3,v1_1,v1_4,v1_0,v1_5,v1_6,v1_7,v1_11⟩ := runScan ha he h g3 g1 g4 g0 g5 g6 g7 g11
    rw [ite_eq_right (by omega)] at h1
    have read1 : Progress m a s1.mem.read8 xs := by rw [b1];exact read
    obtain ⟨s2,h2,p2,b2,v2_3,v2_1,v2_4,v2_0,v2_5,v2_6,v2_7,v2_11⟩ := checkDue ha he read1 hi h1 v1_3 v1_1 v1_4 v1_0 v1_5 v1_6 v1_7 v1_11
    by_cases c2 : selected a idx = true
    · rw [ite_eq_left c2] at h2
      rw [ite_eq_left c2,ite_eq_left c2]
      obtain ⟨s3,h3,p3,b3,v3_3,v3_1,v3_4,v3_0,v3_5,v3_6,v3_7,v3_11,amt⟩ := calculate ha he b2 hi ok h2 v2_3 v2_1 v2_4 v2_0 v2_5 v2_6 v2_7 v2_11
      by_cases c3 : valid a idx
      · rw [ite_eq_left c3] at h3
        rw [ite_eq_left c3,ite_eq_left c3]
        obtain ⟨s4,h4,p4,b4,v4_3,v4_1,v4_4,v4_0,v4_5,v4_6,v4_7,v4_11⟩ := applyDebit ha he b3 hi c3 h3 v3_3 v3_1 v3_4 v3_0 v3_5 v3_6 v3_7 v3_11 (amt c3)
        obtain ⟨s5,h5,p5,b5,v5_3,v5_1,v5_4,v5_0,v5_5,v5_6,v5_7,v5_11⟩ := runAdvance ha he hi h4 v4_3 v4_1 v4_4 v4_0 v4_5 v4_6 v4_7 v4_11
        rw [← b5] at b4
        obtain ⟨s6,h6,p6,b6,status,res⟩ := ih (idx:=idx+1) b4 (by omega) h5 v5_3 v5_1 v5_4 v5_0 v5_5 v5_6 v5_7 v5_11
        rw [show eventsLog e a (.scan :: _) = scanLog e a ++ eventsLog e a _ from rfl,appLog,appLog,appLog]
        exact ⟨s6,h6,p1.join (p2.join (p3.join (p4.join (p5.join (p6))))),b6,status,res.charge hi c2 c3⟩
      rw [ite_eq_right c3] at h3
      rw [ite_eq_right c3,ite_eq_right c3]
      obtain ⟨s4,h4,p4,b4,v4_0⟩ := runInvalid ha he h3 v3_3
      obtain ⟨fr,pub⟩ := publishResult he b3 b4
      rw [show eventsLog e a (.scan :: _) = scanLog e a ++ eventsLog e a _ from rfl,appLog,appLog]
      exact ⟨s4,h4,p1.join (p2.join (p3.join (p4))),fr,v4_0,⟨xs,4,.overflow hi c2 c3,pub⟩⟩
    rw [ite_eq_right c2] at h2
    rw [ite_eq_right c2,ite_eq_right c2]
    obtain ⟨s3,h3,p3,b3,v3_3,v3_1,v3_4,v3_0,v3_5,v3_6,v3_7,v3_11⟩ := runAdvance ha he hi h2 v2_3 v2_1 v2_4 v2_0 v2_5 v2_6 v2_7 v2_11
    rw [← b3] at b2
    obtain ⟨s4,h4,p4,b4,status,res⟩ := ih (idx:=idx+1) b2 (by omega) h3 v3_3 v3_1 v3_4 v3_0 v3_5 v3_6 v3_7 v3_11
    rw [show eventsLog e a (.scan :: _) = scanLog e a ++ eventsLog e a _ from rfl,appLog]
    exact ⟨s4,h4,p1.join (p2.join (p3.join (p4))),b4,status,res.skip hi (by simpa using c2)⟩

end Lantern.Proofs.ARM64.ProcessSlashings

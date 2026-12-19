import LanternProofs.InactivitySchedule
import LanternProofs.InactivityFold
import LanternProofs.ARM64.ProcessInactivityUpdates.Logs

namespace Lantern.Proofs.ARM64.ProcessInactivityUpdates

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.ProcessInactivityUpdates
open Lantern.Proofs.ProcessInactivityUpdates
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
open EthLib.Consensus (hasFlag)

variable {path : Tape}

theorem inspect (ha : admitted e m a) (he : Entry m a)
    (read : Progress m a s.mem.read8 idx) (hi : idx < a.validators)
    (h : Ready e 36 s)
    (g0 : get s 0 = addr (source a idx))
    (g1 : get s 1 = addr (biasPtr a))
    (g2 : get s 2 = addr (recovery a))
    (g3 : get s 3 = addr (a.out))
    (g4 : get s 4 = addr (current a))
    (g5 : get s 5 = addr (atFlag a idx))
    (g6 : get s 6 = addr (dest a idx))
    (g7 : get s 7 = addr (a.validators - idx)) :
    ∃ t, Ready e (if eligible a idx then (if hit a idx then 47 else 56) else 70) t ∧
      Segment e s t (eventsLog e a (check a idx)) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (source a idx) ∧
      get t 1 = addr (biasPtr a) ∧
      get t 2 = addr (recovery a) ∧
      get t 3 = addr (a.out) ∧
      get t 4 = addr (current a) ∧
      get t 5 = addr (atFlag a idx) ∧
      get t 6 = addr (dest a idx) ∧
      get t 7 = addr (a.validators - idx) := by
  obtain ⟨s1,h1,p1,b1,v1_0,v1_1,v1_2,v1_3,v1_4,v1_5,v1_6,v1_7⟩ := runActivation ha he read hi h g0 g1 g2 g3 g4 g5 g6 g7
  by_cases c1 : current a ≤ activation a idx
  · rw [ite_eq_left c1] at h1
    have read1 : Progress m a s1.mem.read8 idx := by rw [b1];exact read
    obtain ⟨s2,h2,p2,b2,v2_0,v2_1,v2_2,v2_3,v2_4,v2_5,v2_6,v2_7⟩ := runInactive ha he read1 hi h1 v1_0 v1_1 v1_2 v1_3 v1_4 v1_5 v1_6 v1_7
    by_cases c2 : slashed a idx = false
    · rw [ite_eq_left c2] at h2
      simp [check,retired,eligible,hit,active,c1,Nat.not_lt.mpr c1,c2]
      exact ⟨s2,h2,p1.join (p2),by rw [b2,b1],v2_0,v2_1,v2_2,v2_3,v2_4,v2_5,v2_6,v2_7⟩
    rw [ite_eq_right c2] at h2
    have read2 : Progress m a s2.mem.read8 idx := by rw [b2,b1];exact read
    obtain ⟨s3,h3,p3,b3,v3_0,v3_1,v3_2,v3_3,v3_4,v3_5,v3_6,v3_7⟩ := runWithdraw ha he read2 hi h2 v2_0 v2_1 v2_2 v2_3 v2_4 v2_5 v2_6 v2_7
    by_cases c3 : withdraw a idx ≤ current a
    · rw [ite_eq_left c3] at h3
      simp [check,retired,eligible,hit,active,c1,Nat.not_lt.mpr c1,show slashed a idx = true by simpa using c2,Nat.not_lt.mpr c3]
      exact ⟨s3,h3,p1.join (p2.join (p3)),by rw [b3,b2,b1],v3_0,v3_1,v3_2,v3_3,v3_4,v3_5,v3_6,v3_7⟩
    rw [ite_eq_right c3] at h3
    simp [check,retired,eligible,hit,active,c1,Nat.not_lt.mpr c1,show slashed a idx = true by simpa using c2,Nat.lt_of_not_ge c3]
    exact ⟨s3,h3,p1.join (p2.join (p3)),by rw [b3,b2,b1],v3_0,v3_1,v3_2,v3_3,v3_4,v3_5,v3_6,v3_7⟩
  rw [ite_eq_right c1] at h1
  have read1 : Progress m a s1.mem.read8 idx := by rw [b1];exact read
  obtain ⟨s2,h2,p2,b2,v2_0,v2_1,v2_2,v2_3,v2_4,v2_5,v2_6,v2_7⟩ := runExitCheck ha he read1 hi h1 v1_0 v1_1 v1_2 v1_3 v1_4 v1_5 v1_6 v1_7
  by_cases c2 : exitAt a idx < current a
  · rw [ite_eq_left c2] at h2
    have read2 : Progress m a s2.mem.read8 idx := by rw [b2,b1];exact read
    obtain ⟨s3,h3,p3,b3,v3_0,v3_1,v3_2,v3_3,v3_4,v3_5,v3_6,v3_7⟩ := runInactive ha he read2 hi h2 v2_0 v2_1 v2_2 v2_3 v2_4 v2_5 v2_6 v2_7
    by_cases c3 : slashed a idx = false
    · rw [ite_eq_left c3] at h3
      simp [check,retired,eligible,hit,active,c1,c2,Nat.not_le.mpr c2,c3]
      exact ⟨s3,h3,p1.join (p2.join (p3)),by rw [b3,b2,b1],v3_0,v3_1,v3_2,v3_3,v3_4,v3_5,v3_6,v3_7⟩
    rw [ite_eq_right c3] at h3
    have read3 : Progress m a s3.mem.read8 idx := by rw [b3,b2,b1];exact read
    obtain ⟨s4,h4,p4,b4,v4_0,v4_1,v4_2,v4_3,v4_4,v4_5,v4_6,v4_7⟩ := runWithdraw ha he read3 hi h3 v3_0 v3_1 v3_2 v3_3 v3_4 v3_5 v3_6 v3_7
    by_cases c4 : withdraw a idx ≤ current a
    · rw [ite_eq_left c4] at h4
      simp [check,retired,eligible,hit,active,c1,c2,Nat.not_le.mpr c2,show slashed a idx = true by simpa using c3,Nat.not_lt.mpr c4]
      exact ⟨s4,h4,p1.join (p2.join (p3.join (p4))),by rw [b4,b3,b2,b1],v4_0,v4_1,v4_2,v4_3,v4_4,v4_5,v4_6,v4_7⟩
    rw [ite_eq_right c4] at h4
    simp [check,retired,eligible,hit,active,c1,c2,Nat.not_le.mpr c2,show slashed a idx = true by simpa using c3,Nat.lt_of_not_ge c4]
    exact ⟨s4,h4,p1.join (p2.join (p3.join (p4))),by rw [b4,b3,b2,b1],v4_0,v4_1,v4_2,v4_3,v4_4,v4_5,v4_6,v4_7⟩
  rw [ite_eq_right c2] at h2
  have read2 : Progress m a s2.mem.read8 idx := by rw [b2,b1];exact read
  obtain ⟨s3,h3,p3,b3,v3_0,v3_1,v3_2,v3_3,v3_4,v3_5,v3_6,v3_7⟩ := runSlashed ha he read2 hi h2 v2_0 v2_1 v2_2 v2_3 v2_4 v2_5 v2_6 v2_7
  by_cases c3 : slashed a idx = true
  · rw [ite_eq_left c3] at h3
    simp [check,retired,eligible,hit,active,c1,c2,Nat.lt_of_not_ge c1,Nat.le_of_not_lt c2,c3]
    exact ⟨s3,h3,p1.join (p2.join (p3)),by rw [b3,b2,b1],v3_0,v3_1,v3_2,v3_3,v3_4,v3_5,v3_6,v3_7⟩
  rw [ite_eq_right c3] at h3
  have read3 : Progress m a s3.mem.read8 idx := by rw [b3,b2,b1];exact read
  obtain ⟨s4,h4,p4,b4,v4_0,v4_1,v4_2,v4_3,v4_4,v4_5,v4_6,v4_7⟩ := runFlag ha he read3 hi h3 v3_0 v3_1 v3_2 v3_3 v3_4 v3_5 v3_6 v3_7
  by_cases c4 : hasFlag (a.flags idx) 1 = false
  · rw [ite_eq_left c4] at h4
    simp [check,retired,eligible,hit,active,c1,c2,Nat.lt_of_not_ge c1,Nat.le_of_not_lt c2,show slashed a idx = false by simpa using c3,c4]
    exact ⟨s4,h4,p1.join (p2.join (p3.join (p4))),by rw [b4,b3,b2,b1],v4_0,v4_1,v4_2,v4_3,v4_4,v4_5,v4_6,v4_7⟩
  rw [ite_eq_right c4] at h4
  simp [check,retired,eligible,hit,active,c1,c2,Nat.lt_of_not_ge c1,Nat.le_of_not_lt c2,show slashed a idx = false by simpa using c3,show hasFlag (a.flags idx) 1 = true by simpa using c4]
  exact ⟨s4,h4,p1.join (p2.join (p3.join (p4))),by rw [b4,b3,b2,b1],v4_0,v4_1,v4_2,v4_3,v4_4,v4_5,v4_6,v4_7⟩

end Lantern.Proofs.ARM64.ProcessInactivityUpdates

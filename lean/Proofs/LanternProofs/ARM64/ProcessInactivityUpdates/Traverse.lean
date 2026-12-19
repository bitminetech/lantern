import LanternProofs.InactivitySchedule
import LanternProofs.InactivityFold
import LanternProofs.ARM64.ProcessInactivityUpdates.Row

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

theorem traverseAll (ha : admitted e m a) (he : Entry m a) (en : need a ≤ a.capacity)
    (nz : current a ≠ 0) {last : EndAt} (scan : Scan a idx last path)
    (read : Progress m a s.mem.read8 idx) (prior : valid a idx)
    (h : Ready e 35 s)
    (g0 : get s 0 = addr (source a idx))
    (g1 : get s 1 = addr (biasPtr a))
    (g2 : get s 2 = addr (recovery a))
    (g3 : get s 3 = addr (a.out))
    (g4 : get s 4 = addr (current a))
    (g5 : get s 5 = addr (atFlag a idx))
    (g6 : get s 6 = addr (dest a idx))
    (g7 : get s 7 = addr (a.validators - idx)) :
    ∃ t, Ready e (returnAt last) t ∧
      Segment e s t (eventsLog e a (path)) ∧
      (∀ q, ¬Writable a q → t.mem.read8 q = m q) ∧
      Result m a (get t 0).toNat t.mem.read8 := by
  induction scan generalizing s with
  | done =>
    obtain ⟨s1,h1,p1,b1,v1_0,v1_1,v1_2,v1_3,v1_4,v1_5,v1_6,v1_7⟩ := runTest ha he h g0 g1 g2 g3 g4 g5 g6 g7
    rw [ite_eq_left (by omega)] at h1
    obtain ⟨s2,h2,p2,b2,v2_0⟩ := runDone ha he h1 v1_3
    rw [b1] at b2
    obtain ⟨output,stored,frame⟩ := read.finish he (Nat.le_refl _) b2
    exact ⟨s2,h2,p1.join (p2),frame,by rw [Result,ite_eq_left en,v2_0];exact ⟨rfl,.inl (success he (.inr prior) output stored)⟩⟩
  | @fail idx hi err =>
    obtain ⟨s1,h1,p1,b1,v1_0,v1_1,v1_2,v1_3,v1_4,v1_5,v1_6,v1_7⟩ := runTest ha he h g0 g1 g2 g3 g4 g5 g6 g7
    rw [ite_eq_right (by omega)] at h1
    have read1 : Progress m a s1.mem.read8 idx := by rw [b1];exact read
    obtain ⟨s2,h2,p2,b2,v2_0,v2_1,v2_2,v2_3,v2_4,v2_5,v2_6,v2_7⟩ := doRow ha he read1 hi nz h1 v1_0 v1_1 v1_2 v1_3 v1_4 v1_5 v1_6 v1_7
    rw [ite_eq_left err] at h2 b2
    rw [← List.append_assoc]
    rw [show eventsLog e a (.test :: _) = testLog e a ++ eventsLog e a _ from rfl,appLog]
    obtain ⟨s3,h3,p3,b3,v3_0⟩ := runInvalid ha he h2 v2_3
    obtain ⟨output,stored,frame⟩ := b2.finish he (Nat.le_of_lt hi) b3
    exact ⟨s3,h3,p1.join (p2.join (p3)),frame,by rw [Result,ite_eq_left en,v3_0];exact ⟨rfl,.inr (rejected he nz hi prior err output stored)⟩⟩
  | @more idx last l hi ok tail ih =>
    obtain ⟨s1,h1,p1,b1,v1_0,v1_1,v1_2,v1_3,v1_4,v1_5,v1_6,v1_7⟩ := runTest ha he h g0 g1 g2 g3 g4 g5 g6 g7
    rw [ite_eq_right (by omega)] at h1
    have read1 : Progress m a s1.mem.read8 idx := by rw [b1];exact read
    obtain ⟨s2,h2,p2,b2,v2_0,v2_1,v2_2,v2_3,v2_4,v2_5,v2_6,v2_7⟩ := doRow ha he read1 hi nz h1 v1_0 v1_1 v1_2 v1_3 v1_4 v1_5 v1_6 v1_7
    rw [ite_eq_right ok] at h2 b2
    rw [← List.append_assoc]
    rw [show eventsLog e a (.test :: _) = testLog e a ++ eventsLog e a _ from rfl,appLog]
    obtain ⟨s3,h3,p3,b3,v3_0,v3_1,v3_2,v3_3,v3_4,v3_5,v3_6,v3_7⟩ := runNext ha he hi h2 v2_0 v2_1 v2_2 v2_3 v2_4 v2_5 v2_6 v2_7
    rw [← b3] at b2
    obtain ⟨s4,h4,p4,b4,res⟩ := ih b2 (nextValid prior ok) h3 v3_0 v3_1 v3_2 v3_3 v3_4 v3_5 v3_6 v3_7
    exact ⟨s4,h4,p1.join (p2.join (p3.join (p4))),b4,res⟩

end Lantern.Proofs.ARM64.ProcessInactivityUpdates

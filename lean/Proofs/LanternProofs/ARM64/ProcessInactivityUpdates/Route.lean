import LanternProofs.InactivitySchedule
import LanternProofs.InactivityFold
import LanternProofs.ARM64.ProcessInactivityUpdates.Traverse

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

theorem prepare (ha : admitted e m a) (he : Entry m a)
    (read : Progress m a s.mem.read8 0)
    (h : Ready e 15 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (a.config))
    (g3 : get s 3 = addr (a.out))
    (g7 : get s 7 = addr (a.validators))
    (g10 : get s 10 = addr (field a))
    (g4 : get s 4 = addr (current a)) :
    ∃ t, Ready e 29 t ∧
      Segment e s t (eventsLog e a (setup a)) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 1 = addr (biasPtr a) ∧
      get t 3 = addr (a.out) ∧
      get t 7 = addr (a.validators) ∧
      get t 10 = addr (field a) ∧
      get t 4 = addr (current a) ∧
      get t 2 = addr (recovery a) ∧
      get t 11 = addr (flagsField a) := by
  obtain ⟨s1,h1,p1,b1,v1_0,v1_1,v1_3,v1_7,v1_10,v1_4,v1_2,v1_11,v1_8⟩ := runFinal ha he read h g0 g1 g3 g7 g10 g4
  unfold setup
  by_cases c1 : a.finalized.toNat < current a
  · rw [ite_eq_left c1] at h1
    rw [ite_eq_left c1,biasPtr,ite_eq_left c1]
    obtain ⟨s2,h2,p2,b2,v2_0,v2_1,v2_3,v2_7,v2_10,v2_4,v2_2,v2_11⟩ := runDelay ha he c1 h1 v1_0 v1_1 v1_3 v1_7 v1_10 v1_4 v1_2 v1_11 v1_8
    by_cases c2 : a.finalized.toNat+5 < current a
    · rw [ite_eq_left c2] at h2
      rw [ite_eq_left c2,recoveryOff c2]
      exact ⟨s2,h2,p1.join (p2),by rw [b2,b1],v2_0,v2_1,v2_3,v2_7,v2_10,v2_4,v2_2,v2_11⟩
    rw [ite_eq_right c2] at h2
    rw [ite_eq_right c2,recoveryOn c1 c2]
    have read2 : Progress m a s2.mem.read8 0 := by rw [b2,b1];exact read
    obtain ⟨s3,h3,p3,b3,v3_0,v3_1,v3_3,v3_7,v3_10,v3_4,v3_2,v3_11⟩ := runRate ha he read2 h2 v2_0 v2_1 v2_3 v2_7 v2_10 v2_4 v2_2 v2_11
    exact ⟨s3,h3,p1.join (p2.join (p3)),by rw [b3,b2,b1],v3_0,v3_1,v3_3,v3_7,v3_10,v3_4,v3_2,v3_11⟩
  rw [ite_eq_right c1] at h1
  rw [ite_eq_right c1,biasPtr,ite_eq_right c1,recovery,ite_eq_right (fun h => c1 h.1)]
  obtain ⟨s2,h2,p2,b2,v2_0,v2_1,v2_3,v2_7,v2_10,v2_4,v2_2,v2_11⟩ := runInvalidTime ha he h1 v1_0 v1_1 v1_3 v1_7 v1_10 v1_4 v1_2 v1_11
  exact ⟨s2,h2,p1.join (p2),by rw [b2,b1],v2_0,v2_1,v2_3,v2_7,v2_10,v2_4,v2_2,v2_11⟩

theorem route (ha : admitted e m a) (he : Entry m a) {last : EndAt} (sched : Schedule a last path)
    (h : Ready e 0 s) (orig : s.mem.read8 = m)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (a.config))
    (g2 : get s 2 = addr (a.scratch))
    (g3 : get s 3 = addr (a.out)) :
    ∃ t, Ready e (returnAt last) t ∧
      Segment e s t (eventsLog e a (path)) ∧
      (∀ q, ¬Writable a q → t.mem.read8 q = m q) ∧
      Result m a (get t 0).toNat t.mem.read8 := by
  have read : Progress m a s.mem.read8 0 := by rw [orig];exact Lantern.Proofs.ProcessInactivityUpdates.begin he
  obtain ⟨s1,h1,p1,b1,v1_0,v1_1,v1_3,v1_7,v1_10⟩ := runRoom ha he read h g0 g1 g2 g3
  cases sched with
  | short low =>
    rw [ite_eq_left low] at h1
    obtain ⟨s2,h2,p2,b2,v2_0⟩ := runShort ha h1
    have same : s2.mem.read8 = m := by rw [b2,b1,orig]
    exact ⟨s2,h2,p1.join (p2),fun _ _ => congrFun same _,by rw [Result,ite_eq_right (Nat.not_le.mpr low),v2_0];exact ⟨rfl,same⟩⟩
  | zero en hz =>
    rw [ite_eq_right (Nat.not_lt.mpr en)] at h1
    have read1 : Progress m a s1.mem.read8 0 := by rw [b1];exact read
    obtain ⟨s2,h2,p2,b2,v2_0,v2_1,v2_3,v2_7,v2_10,v2_4⟩ := runGenesis ha he read1 h1 v1_0 v1_1 v1_3 v1_7 v1_10
    rw [ite_eq_left hz] at h2
    obtain ⟨s3,h3,p3,b3,v3_0⟩ := runDone ha he h2 v2_3
    rw [b2] at b3
    obtain ⟨output,stored,frame⟩ := read1.finish he (Nat.zero_le _) b3
    exact ⟨s3,h3,p1.join (p2.join (p3)),frame,by rw [Result,ite_eq_left en,v3_0];exact ⟨rfl,.inl (success he (.inl hz) output (genesis hz stored))⟩⟩
  | @go last l en nz scan =>
    rw [ite_eq_right (Nat.not_lt.mpr en)] at h1
    have read1 : Progress m a s1.mem.read8 0 := by rw [b1];exact read
    obtain ⟨s2,h2,p2,b2,v2_0,v2_1,v2_3,v2_7,v2_10,v2_4⟩ := runGenesis ha he read1 h1 v1_0 v1_1 v1_3 v1_7 v1_10
    rw [ite_eq_right nz] at h2
    have read2 : Progress m a s2.mem.read8 0 := by rw [b2,b1];exact read
    obtain ⟨s3,h3,p3,b3,v3_0,v3_1,v3_3,v3_7,v3_10,v3_4,v3_2,v3_11⟩ := prepare ha he read2 h2 v2_0 v2_1 v2_3 v2_7 v2_10 v2_4
    have read3 : Progress m a s3.mem.read8 0 := by rw [b3,b2,b1];exact read
    obtain ⟨s4,h4,p4,b4,v4_0,v4_1,v4_2,v4_3,v4_4,v4_5,v4_6,v4_7⟩ := runInit ha he read3 h3 v3_0 v3_1 v3_3 v3_7 v3_10 v3_4 v3_2 v3_11
    have read4 : Progress m a s4.mem.read8 0 := by rw [b4,b3,b2,b1];exact read
    obtain ⟨s5,h5,p5,b5,res⟩ := traverseAll ha he en nz scan read4 (by intro i hi;omega) h4 v4_0 v4_1 v4_2 v4_3 v4_4 v4_5 v4_6 v4_7
    rw [show eventsLog e a (.room :: .genesis :: _) = roomLog e a ++ (genesisLog e a ++ eventsLog e a _) from rfl,appLog]
    exact ⟨s5,h5,p1.join (p2.join (p3.join (p4.join (p5)))),b5,res⟩

end Lantern.Proofs.ARM64.ProcessInactivityUpdates

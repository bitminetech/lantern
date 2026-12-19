import LanternProofs.SlashingPenaltySchedule
import LanternProofs.ARM64.ProcessSlashings.Logs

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

theorem calculate (ha : admitted e m a) (he : Entry m a)
    (read : Progress m a s.mem.read8 xs) (hi : idx < a.validators) (ok : safe a)
    (h : Ready e 74 s)
    (g3 : get s 3 = addr (a.out))
    (g1 : get s 1 = addr (record a idx))
    (g4 : get s 4 = addr (a.validators - idx))
    (g0 : get s 0 = addr (due a))
    (g5 : get s 5 = addr (cell a idx))
    (g6 : get s 6 = addr (rate a))
    (g7 : get s 7 = addr (divisor a))
    (g11 : get s 11 = addr (1000000000)) :
    ∃ t, Ready e (if valid a idx then 84 else 97) t ∧
      Segment e s t (eventsLog e a (cost a idx)) ∧
      Progress m a t.mem.read8 xs ∧
      get t 3 = addr (a.out) ∧
      get t 1 = addr (record a idx) ∧
      get t 4 = addr (a.validators - idx) ∧
      get t 0 = addr (due a) ∧
      get t 5 = addr (cell a idx) ∧
      get t 6 = addr (rate a) ∧
      get t 7 = addr (divisor a) ∧
      get t 11 = addr (1000000000) ∧
      (valid a idx → get t 8 = addr (penalty a idx)) := by
  obtain ⟨s1,h1,p1,b1,v1_3,v1_1,v1_4,v1_0,v1_5,v1_6,v1_7,v1_11,v1_8⟩ := runProduct ha he ((read.read he hi (off:=80) (by decide) (by decide)).trans (effectiveRead he idx hi)) hi ok h g3 g1 g4 g0 g5 g6 g7 g11
  unfold cost
  by_cases c1 : 2^64 ≤ product a idx
  · rw [ite_eq_left c1] at h1
    rw [ite_eq_left c1]
    have bad : ¬valid a idx := by unfold valid;omega
    rw [ite_eq_right bad]
    have read1 : Progress m a s1.mem.read8 xs := by rw [b1];exact read
    exact ⟨s1,h1,p1,read1,v1_3,v1_1,v1_4,v1_0,v1_5,v1_6,v1_7,v1_11,fun h => False.elim (bad h)⟩
  rw [ite_eq_right c1] at h1
  rw [ite_eq_right c1]
  have fit : product a idx < 2^64 := by omega
  obtain ⟨s2,h2,p2,b2,v2_3,v2_1,v2_4,v2_0,v2_5,v2_6,v2_7,v2_11,v2_8⟩ := runForked ha he ok h1 v1_3 v1_1 v1_4 v1_0 v1_5 v1_6 v1_7 v1_11 v1_8
  by_cases c2 : modern a.fork = true
  · rw [ite_eq_left c2] at h2
    rw [ite_eq_left c2]
    have eq : penalty a idx = product a idx := ite_eq_left c2
    have good : valid a idx := ⟨fit,by rw [eq];exact fit⟩
    rw [ite_eq_left good]
    have read2 : Progress m a s2.mem.read8 xs := by rw [b2,b1];exact read
    rw [← eq] at v2_8
    exact ⟨s2,h2,p1.join (p2),read2,v2_3,v2_1,v2_4,v2_0,v2_5,v2_6,v2_7,v2_11,fun _ => v2_8⟩
  rw [ite_eq_right c2] at h2
  rw [ite_eq_right c2]
  obtain ⟨s3,h3,p3,b3,v3_3,v3_1,v3_4,v3_0,v3_5,v3_6,v3_7,v3_11,v3_8⟩ := runOlder ha he ok fit c2 h2 v2_3 v2_1 v2_4 v2_0 v2_5 v2_6 v2_7 v2_11 v2_8
  by_cases c3 : 2^64 ≤ penalty a idx
  · rw [ite_eq_left c3] at h3
    rw [ite_eq_left c3]
    have bad : ¬valid a idx := by unfold valid;omega
    rw [ite_eq_right bad]
    have read3 : Progress m a s3.mem.read8 xs := by rw [b3,b2,b1];exact read
    exact ⟨s3,h3,p1.join (p2.join (p3)),read3,v3_3,v3_1,v3_4,v3_0,v3_5,v3_6,v3_7,v3_11,fun h => False.elim (bad h)⟩
  rw [ite_eq_right c3] at h3
  rw [ite_eq_right c3]
  have good : valid a idx := ⟨fit,by omega⟩
  obtain ⟨s4,h4,p4,b4,v4_3,v4_1,v4_4,v4_0,v4_5,v4_6,v4_7,v4_11,v4_8⟩ := runExtra ha he ok fit c2 h3 v3_3 v3_1 v3_4 v3_0 v3_5 v3_6 v3_7 v3_11 v3_8
  rw [ite_eq_left good]
  have read4 : Progress m a s4.mem.read8 xs := by rw [b4,b3,b2,b1];exact read
  exact ⟨s4,h4,p1.join (p2.join (p3.join (p4))),read4,v4_3,v4_1,v4_4,v4_0,v4_5,v4_6,v4_7,v4_11,fun _ => v4_8⟩

end Lantern.Proofs.ARM64.ProcessSlashings

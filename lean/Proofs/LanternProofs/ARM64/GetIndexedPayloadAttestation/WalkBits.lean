import LanternProofs.PayloadIndexSchedule
import LanternProofs.ARM64.GetIndexedPayloadAttestation.Logs

namespace Lantern.Proofs.ARM64.GetIndexedPayloadAttestation

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.GetIndexedPayloadAttestation
open Lantern.Proofs.GetIndexedPayloadAttestation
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
open Lantern.Reference.GetPtc (count width slotsPerEpoch)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {j : Nat}

variable {path : Tape}

theorem walkBits (ha : admitted e m a) (he : Entry m a) (en : sufficient a) (hit : available a)
    (hj : j < groups a.preset) (fuel : k+n = bits a.preset)
    (read : Progress m a s.mem.read8 (pos a j k))
    (h : Ready e (if k < bits a.preset then 28 else 37) s)
    (g0 : get s 0 = addr (seat a (pos a j k)))
    (g1 : get s 1 = addr (maskAddr a j))
    (g2 : get s 2 = addr (cell a (selected a (pos a j k)).length))
    (g3 : get s 3 = addr (a.out))
    (g6 : get s 6 = addr (groups a.preset - j))
    (g4 : get s 4 = addr (mask a j k))
    (g5 : get s 5 = addr (bits a.preset - k)) :
    ∃ t, Ready e 37 t ∧
      Segment e s t (eventsLog e a (scan a j n k)) ∧
      Progress m a t.mem.read8 (pos a j (bits a.preset)) ∧
      get t 0 = addr (seat a (pos a j (bits a.preset))) ∧
      get t 1 = addr (maskAddr a j) ∧
      get t 2 = addr (cell a (selected a (pos a j (bits a.preset))).length) ∧
      get t 3 = addr (a.out) ∧
      get t 6 = addr (groups a.preset - j) := by
  induction n generalizing s k with
  | zero =>
    rw [Nat.add_zero] at fuel
    subst k
    rw [ite_eq_right (Nat.lt_irrefl _)] at h
    exact ⟨s,h,fun _ _ w => w,read,g0,g1,g2,g3,g6⟩
  | succ n ih =>
    have hk : k < bits a.preset := by omega
    rw [ite_eq_left hk] at h
    obtain ⟨s1,h1,p1,b1,v1_0,v1_1,v1_2,v1_3,v1_6,v1_4,v1_5⟩ := runTest ha he hj hk h g0 g1 g2 g3 g6 g4 g5
    have read1 : Progress m a s1.mem.read8 (pos a j k) := by rw [b1];exact read
    rw [scan]
    by_cases no : chosen a (pos a j k) ≠ true
    · rw [ite_eq_left no] at h1 ⊢
      have prog : Progress m a s1.mem.read8 (pos a j k+1) := read1.skip no
      have ptr : get s1 2 = addr (cell a (selected a (pos a j k+1)).length) := by
        rw [oneMore,ite_eq_right no,List.append_nil]
        exact v1_2
      obtain ⟨s3,h3,p3,b3,v3_0,v3_1,v3_2,v3_3,v3_6,v3_4,v3_5⟩ := runNext ha he hj hk h1 v1_0 v1_1 ptr v1_3 v1_6 v1_4 v1_5
      have read3 : Progress m a s3.mem.read8 (pos a j (k+1)) := by rw [b3];exact prog
      obtain ⟨s4,h4,p4,b4,v4_0,v4_1,v4_2,v4_3,v4_6⟩ := ih (by omega) read3 h3 v3_0 v3_1 v3_2 v3_3 v3_6 v3_4 v3_5
      exact ⟨s4,h4,p1.join (p3.join (p4)),b4,v4_0,v4_1,v4_2,v4_3,v4_6⟩
    rw [ite_eq_right no] at h1 ⊢
    have yes := Classical.byContradiction no
    obtain ⟨s2,h2,p2,b2,v2_0,v2_1,v2_2,v2_3,v2_6,v2_4,v2_5⟩ := runAppend ha he read1.frame en hit hj hk yes h1 v1_0 v1_1 v1_2 v1_3 v1_6 v1_4 v1_5
    have prog : Progress m a s2.mem.read8 (pos a j k+1) := read1.push he en hit (posLt hj hk) yes b2
    have ptr : get s2 2 = addr (cell a (selected a (pos a j k+1)).length) := by
      rw [oneMore,ite_eq_left yes,List.length_append,List.length_singleton]
      exact v2_2
    obtain ⟨s3,h3,p3,b3,v3_0,v3_1,v3_2,v3_3,v3_6,v3_4,v3_5⟩ := runNext ha he hj hk h2 v2_0 v2_1 ptr v2_3 v2_6 v2_4 v2_5
    have read3 : Progress m a s3.mem.read8 (pos a j (k+1)) := by rw [b3];exact prog
    obtain ⟨s4,h4,p4,b4,v4_0,v4_1,v4_2,v4_3,v4_6⟩ := ih (by omega) read3 h3 v3_0 v3_1 v3_2 v3_3 v3_6 v3_4 v3_5
    exact ⟨s4,h4,p1.join (p2.join (p3.join (p4))),b4,v4_0,v4_1,v4_2,v4_3,v4_6⟩

end Lantern.Proofs.ARM64.GetIndexedPayloadAttestation

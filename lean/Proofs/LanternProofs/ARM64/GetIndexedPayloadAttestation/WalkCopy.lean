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

theorem walkCopy (ha : admitted e m a) (he : Entry m a) (en : sufficient a) (hit : available a)
    (fuel : idx+n = 6)
    (read : Copied m a s.mem.read8 (3 * idx))
    (h : Ready e (if idx < 6 then 48 else 58) s)
    (g0 : get s 0 = addr (a.out+168))
    (g1 : get s 1 = addr (payloadAddr a (3 * idx)))
    (g2 : get s 2 = addr (dest a (3 * idx)))
    (g3 : get s 3 = addr (a.out))
    (g6 : get s 6 = addr (6 - idx)) :
    ∃ t, Ready e 58 t ∧
      Segment e s t (eventsLog e a (moveWords n idx)) ∧
      Copied m a t.mem.read8 (3*6) ∧
      get t 0 = addr (a.out+168) ∧
      get t 1 = addr (payloadAddr a (3*6)) ∧
      get t 2 = addr (dest a (3*6)) ∧
      get t 3 = addr (a.out) ∧
      get t 6 = addr (6-6) := by
  induction n generalizing s idx with
  | zero =>
    rw [Nat.add_zero] at fuel
    subst idx
    rw [ite_eq_right (Nat.lt_irrefl _)] at h
    exact ⟨s,h,fun _ _ w => w,read,g0,g1,g2,g3,g6⟩
  | succ n ih =>
    have hi : idx < 6 := by omega
    rw [ite_eq_left hi] at h
    obtain ⟨s1,h1,p1,b1,v1_0,v1_1,v1_2,v1_3,v1_6,v1_5,v1_7⟩ := runFirst ha he read.frame en hit hi h g0 g1 g2 g3 g6
    obtain ⟨s2,h2,p2,b2,v2_0,v2_1,v2_2,v2_3,v2_6,v2_7⟩ := runSecond ha he en hit hi h1 v1_0 v1_1 v1_2 v1_3 v1_6 v1_5 v1_7
    obtain ⟨s3,h3,p3,b3,v3_0,v3_1,v3_2,v3_3,v3_6⟩ := runThird ha he en hit hi h2 v2_0 v2_1 v2_2 v2_3 v2_6 v2_7
    obtain ⟨s4,h4,p4,b4,v4_0,v4_1,v4_2,v4_3,v4_6⟩ := runRotate ha he hi h3 v3_0 v3_1 v3_2 v3_3 v3_6
    have r1 := read.push he en hit (by omega) b1
    have r2 := r1.push he en hit (by omega) b2
    have r3 := r2.push he en hit (by omega) b3
    have read4 : Copied m a s4.mem.read8 (3*(idx+1)) := by
      rw [b4,show 3*(idx+1) = 3 * idx+2+1 by omega]
      exact r3
    obtain ⟨s5,h5,p5,b5,v5_0,v5_1,v5_2,v5_3,v5_6⟩ := ih (by omega) read4 h4 v4_0 v4_1 v4_2 v4_3 v4_6
    rw [moveWords]
    exact ⟨s5,h5,p1.join (p2.join (p3.join (p4.join (p5)))),b5,v5_0,v5_1,v5_2,v5_3,v5_6⟩

end Lantern.Proofs.ARM64.GetIndexedPayloadAttestation

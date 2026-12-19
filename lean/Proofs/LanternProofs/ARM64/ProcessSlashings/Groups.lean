import LanternProofs.SlashingPenaltySchedule
import LanternProofs.ARM64.ProcessSlashings.Combine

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

theorem groupAll (ha : admitted e m a) (he : Entry m a) (en : sufficient a)
    (activeOk : total a < 2^64) (fuel : idx+4*n = window a.preset) (small : acc < 2^64)
    (sumEq : acc+recent a (4*n) idx = raw a)
    (orig : s.mem.read8 = m)
    (h : Ready e (if idx < window a.preset then 37 else 43) s)
    (g0 : get s 0 = addr (a.state))
    (g3 : get s 3 = addr (a.out))
    (g10 : get s 10 = addr (field a))
    (g7 : get s 7 = addr (stake a))
    (g4 : get s 4 = addr (window a.preset - idx))
    (g1 : get s 1 = addr (slash a idx))
    (g8 : get s 8 = addr (acc)) :
    ∃ t, Ready e (returnAt (scaledEnd a)) t ∧
      Segment e s t (eventsLog e a (groups a n idx acc)) ∧
      Unchanged m a t.mem.read8 ∧
      Result m a (get t 0).toNat t.mem.read8 := by
  induction n generalizing idx acc s with
  | zero =>
    rw [ite_eq_right (by omega)] at h
    rw [Nat.mul_zero,recent,Nat.add_zero] at sumEq
    subst acc
    exact multiplyAll ha he en activeOk small orig h g0 g3 g10 g7 g8
  | succ n ih =>
    have hi : idx+4 ≤ window a.preset := by omega
    rw [ite_eq_left (by omega)] at h
    rw [groups]
    rw [show 4*(n+1) = 4*n+4 by omega,recent,recent,recent,recent,show idx+1+1=idx+2 by omega,show idx+2+1=idx+3 by omega,show idx+3+1=idx+4 by omega] at sumEq
    obtain ⟨s1,h1,p1,b1,v1_0,v1_3,v1_10,v1_7,v1_4,v1_1,v1_8⟩ := runRecent (idx:=idx) (acc:=acc) ha he orig (by omega) small h g0 g3 g10 g7 g4 g1 g8
    by_cases c1 : 2^64 ≤ acc+(a.slashes idx).toNat
    · rw [ite_eq_left c1] at h1
      rw [ite_eq_left c1]
      have ge : 2^64 ≤ scaled a := by have := rawLe a;omega
      rw [scaledEnd,ite_eq_left ge]
      have bad : ¬safe a := fun h => Nat.not_lt.mpr ge h.2
      obtain ⟨s2,h2,p2,b2,v2_0⟩ := runInvalid ha he h1 v1_3
      have o1 : s1.mem.read8 = m := by rw [b1,orig]
      rw [o1] at b2
      obtain ⟨fr,res⟩ := overflow he en bad b2
      exact ⟨s2,h2,p1.join (p2),fr,by rw [v2_0];exact res⟩
    rw [ite_eq_right c1] at h1
    rw [ite_eq_right c1]
    obtain ⟨s2,h2,p2,b2,v2_0,v2_3,v2_10,v2_7,v2_4,v2_1,v2_8⟩ := runBump (idx:=idx) (acc:=acc+(a.slashes idx).toNat) ha he (by omega) h1 v1_0 v1_3 v1_10 v1_7 v1_4 v1_1 v1_8
    rw [ite_eq_left (by omega)] at h2
    have o2 : s2.mem.read8 = m := by rw [b2,b1,orig]
    obtain ⟨s3,h3,p3,b3,v3_0,v3_3,v3_10,v3_7,v3_4,v3_1,v3_8⟩ := runRecent (idx:=idx+1) (acc:=acc+(a.slashes idx).toNat) ha he o2 (by omega) (by omega) h2 v2_0 v2_3 v2_10 v2_7 v2_4 v2_1 v2_8
    by_cases c3 : 2^64 ≤ acc+(a.slashes idx).toNat+(a.slashes (idx+1)).toNat
    · rw [ite_eq_left c3] at h3
      rw [ite_eq_left c3]
      have ge : 2^64 ≤ scaled a := by have := rawLe a;omega
      rw [scaledEnd,ite_eq_left ge]
      have bad : ¬safe a := fun h => Nat.not_lt.mpr ge h.2
      obtain ⟨s4,h4,p4,b4,v4_0⟩ := runInvalid ha he h3 v3_3
      have o3 : s3.mem.read8 = m := by rw [b3,b2,b1,orig]
      rw [o3] at b4
      obtain ⟨fr,res⟩ := overflow he en bad b4
      exact ⟨s4,h4,p1.join (p2.join (p3.join (p4))),fr,by rw [v4_0];exact res⟩
    rw [ite_eq_right c3] at h3
    rw [ite_eq_right c3]
    obtain ⟨s4,h4,p4,b4,v4_0,v4_3,v4_10,v4_7,v4_4,v4_1,v4_8⟩ := runBump (idx:=idx+1) (acc:=acc+(a.slashes idx).toNat+(a.slashes (idx+1)).toNat) ha he (by omega) h3 v3_0 v3_3 v3_10 v3_7 v3_4 v3_1 v3_8
    rw [ite_eq_left (by omega)] at h4
    have o4 : s4.mem.read8 = m := by rw [b4,b3,b2,b1,orig]
    obtain ⟨s5,h5,p5,b5,v5_0,v5_3,v5_10,v5_7,v5_4,v5_1,v5_8⟩ := runRecent (idx:=idx+2) (acc:=acc+(a.slashes idx).toNat+(a.slashes (idx+1)).toNat) ha he o4 (by omega) (by omega) h4 v4_0 v4_3 v4_10 v4_7 v4_4 v4_1 v4_8
    by_cases c5 : 2^64 ≤ acc+(a.slashes idx).toNat+(a.slashes (idx+1)).toNat+(a.slashes (idx+2)).toNat
    · rw [ite_eq_left c5] at h5
      rw [ite_eq_left c5]
      have ge : 2^64 ≤ scaled a := by have := rawLe a;omega
      rw [scaledEnd,ite_eq_left ge]
      have bad : ¬safe a := fun h => Nat.not_lt.mpr ge h.2
      obtain ⟨s6,h6,p6,b6,v6_0⟩ := runInvalid ha he h5 v5_3
      have o5 : s5.mem.read8 = m := by rw [b5,b4,b3,b2,b1,orig]
      rw [o5] at b6
      obtain ⟨fr,res⟩ := overflow he en bad b6
      exact ⟨s6,h6,p1.join (p2.join (p3.join (p4.join (p5.join (p6))))),fr,by rw [v6_0];exact res⟩
    rw [ite_eq_right c5] at h5
    rw [ite_eq_right c5]
    obtain ⟨s6,h6,p6,b6,v6_0,v6_3,v6_10,v6_7,v6_4,v6_1,v6_8⟩ := runBump (idx:=idx+2) (acc:=acc+(a.slashes idx).toNat+(a.slashes (idx+1)).toNat+(a.slashes (idx+2)).toNat) ha he (by omega) h5 v5_0 v5_3 v5_10 v5_7 v5_4 v5_1 v5_8
    rw [ite_eq_left (by omega)] at h6
    have o6 : s6.mem.read8 = m := by rw [b6,b5,b4,b3,b2,b1,orig]
    obtain ⟨s7,h7,p7,b7,v7_0,v7_3,v7_10,v7_7,v7_4,v7_1,v7_8⟩ := runRecent (idx:=idx+3) (acc:=acc+(a.slashes idx).toNat+(a.slashes (idx+1)).toNat+(a.slashes (idx+2)).toNat) ha he o6 (by omega) (by omega) h6 v6_0 v6_3 v6_10 v6_7 v6_4 v6_1 v6_8
    by_cases c7 : 2^64 ≤ acc+(a.slashes idx).toNat+(a.slashes (idx+1)).toNat+(a.slashes (idx+2)).toNat+(a.slashes (idx+3)).toNat
    · rw [ite_eq_left c7] at h7
      rw [ite_eq_left c7]
      have ge : 2^64 ≤ scaled a := by have := rawLe a;omega
      rw [scaledEnd,ite_eq_left ge]
      have bad : ¬safe a := fun h => Nat.not_lt.mpr ge h.2
      obtain ⟨s8,h8,p8,b8,v8_0⟩ := runInvalid ha he h7 v7_3
      have o7 : s7.mem.read8 = m := by rw [b7,b6,b5,b4,b3,b2,b1,orig]
      rw [o7] at b8
      obtain ⟨fr,res⟩ := overflow he en bad b8
      exact ⟨s8,h8,p1.join (p2.join (p3.join (p4.join (p5.join (p6.join (p7.join (p8))))))),fr,by rw [v8_0];exact res⟩
    rw [ite_eq_right c7] at h7
    rw [ite_eq_right c7]
    obtain ⟨s8,h8,p8,b8,v8_0,v8_3,v8_10,v8_7,v8_4,v8_1,v8_8⟩ := runBump (idx:=idx+3) (acc:=acc+(a.slashes idx).toNat+(a.slashes (idx+1)).toNat+(a.slashes (idx+2)).toNat+(a.slashes (idx+3)).toNat) ha he (by omega) h7 v7_0 v7_3 v7_10 v7_7 v7_4 v7_1 v7_8
    have o8 : s8.mem.read8 = m := by rw [b8,b7,b6,b5,b4,b3,b2,b1,orig]
    obtain ⟨s9,h9,p9,b9,res⟩ := ih (idx:=idx+4) (acc:=acc+(a.slashes idx).toNat+(a.slashes (idx+1)).toNat+(a.slashes (idx+2)).toNat+(a.slashes (idx+3)).toNat) (by omega) (by omega) (by omega) o8 h8 v8_0 v8_3 v8_10 v8_7 v8_4 v8_1 v8_8
    exact ⟨s9,h9,p1.join (p2.join (p3.join (p4.join (p5.join (p6.join (p7.join (p8.join (p9)))))))),b9,res⟩

end Lantern.Proofs.ARM64.ProcessSlashings

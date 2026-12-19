import LanternProofs.SlashingPenaltySchedule
import LanternProofs.RISCV64.ProcessSlashings.Combine

noncomputable section
namespace Lantern.Proofs.RISCV64.ProcessSlashings

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ProcessSlashings
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.ProcessSlashings

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Mode}


variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {acc : Nat} {xs : Array UInt64}

variable {path : Tape}

theorem groupAll (ha : admitted e m a) (he : Entry m a) (en : sufficient a)
    (activeOk : total a < 2^64) (fuel : idx+4*n = window a.preset) (small : acc < 2^64)
    (sumEq : acc+recent a (4*n) idx = raw a)
    (orig : s.mem = m)
    (h : Ready e a.mode (if idx < window a.preset then 140 else 168) u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g13 : s.reg 13 = addr (a.out))
    (g7 : s.reg 7 = addr (field a))
    (g17 : s.reg 17 = addr (stake a))
    (g14 : s.reg 14 = addr (window a.preset - idx))
    (g11 : s.reg 11 = addr (slash a idx))
    (g5 : s.reg 5 = addr (acc)) :
    ∃ v t, Ready e a.mode (returnAt (scaledEnd a)) v t ∧
      Segment e u s v t (eventsLog e a (groups a n idx acc)) ∧
      Unchanged m a t.mem ∧
      Held e t ∧
      Result m a (t.reg 10).toNat t.mem := by
  induction n generalizing idx acc u s with
  | zero =>
    rw [ite_eq_right (by omega)] at h
    rw [Nat.mul_zero,recent,Nat.add_zero] at sumEq
    subst acc
    exact multiplyAll ha he en activeOk small orig h keep g10 g13 g7 g17 g5
  | succ n ih =>
    have hi : idx+4 ≤ window a.preset := by omega
    rw [ite_eq_left (by omega)] at h
    rw [groups]
    rw [show 4*(n+1) = 4*n+4 by omega,recent,recent,recent,recent,show idx+1+1=idx+2 by omega,show idx+2+1=idx+3 by omega,show idx+3+1=idx+4 by omega] at sumEq
    obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_13,v1_7,v1_17,v1_14,v1_11,v1_6,v1_5⟩ := runRecent (idx:=idx) (acc:=acc) ha he orig (by omega) small h keep g10 g13 g7 g17 g14 g11 g5
    by_cases c1 : 2^64 ≤ acc+(a.slashes idx).toNat
    · rw [ite_eq_left c1] at h1
      rw [ite_eq_left c1]
      have ge : 2^64 ≤ scaled a := by have := rawLe a;omega
      rw [scaledEnd,ite_eq_left ge]
      have bad : ¬safe a := fun h => Nat.not_lt.mpr ge h.2
      obtain ⟨u2,s2,h2,p2,b2,k2,v2_10⟩ := runInvalid ha he h1 k1 v1_13
      have o1 : s1.mem = m := by rw [b1,orig]
      rw [o1] at b2
      obtain ⟨fr,res⟩ := overflow he en bad b2
      exact ⟨u2,s2,h2,p1.join (p2),fr,k2,by rw [v2_10];exact res⟩
    rw [ite_eq_right c1] at h1
    rw [ite_eq_right c1]
    obtain ⟨u2,s2,h2,p2,b2,k2,v2_10,v2_13,v2_7,v2_17,v2_14,v2_11,v2_5⟩ := runStoreSum (idx:=idx) (acc:=acc) ha he (by omega) h1 k1 v1_10 v1_13 v1_7 v1_17 v1_14 v1_11 v1_6 v1_5
    obtain ⟨u3,s3,h3,p3,b3,k3,v3_10,v3_13,v3_7,v3_17,v3_14,v3_11,v3_5⟩ := runBump (idx:=idx) (acc:=acc+(a.slashes idx).toNat) ha he (by omega) h2 k2 v2_10 v2_13 v2_7 v2_17 v2_14 v2_11 v2_5
    rw [ite_eq_left (by omega)] at h3
    have o3 : s3.mem = m := by rw [b3,b2,b1,orig]
    obtain ⟨u4,s4,h4,p4,b4,k4,v4_10,v4_13,v4_7,v4_17,v4_14,v4_11,v4_6,v4_5⟩ := runRecent (idx:=idx+1) (acc:=acc+(a.slashes idx).toNat) ha he o3 (by omega) (by omega) h3 k3 v3_10 v3_13 v3_7 v3_17 v3_14 v3_11 v3_5
    by_cases c4 : 2^64 ≤ acc+(a.slashes idx).toNat+(a.slashes (idx+1)).toNat
    · rw [ite_eq_left c4] at h4
      rw [ite_eq_left c4]
      have ge : 2^64 ≤ scaled a := by have := rawLe a;omega
      rw [scaledEnd,ite_eq_left ge]
      have bad : ¬safe a := fun h => Nat.not_lt.mpr ge h.2
      obtain ⟨u5,s5,h5,p5,b5,k5,v5_10⟩ := runInvalid ha he h4 k4 v4_13
      have o4 : s4.mem = m := by rw [b4,b3,b2,b1,orig]
      rw [o4] at b5
      obtain ⟨fr,res⟩ := overflow he en bad b5
      exact ⟨u5,s5,h5,p1.join (p2.join (p3.join (p4.join (p5)))),fr,k5,by rw [v5_10];exact res⟩
    rw [ite_eq_right c4] at h4
    rw [ite_eq_right c4]
    obtain ⟨u5,s5,h5,p5,b5,k5,v5_10,v5_13,v5_7,v5_17,v5_14,v5_11,v5_5⟩ := runStoreSum (idx:=idx+1) (acc:=acc+(a.slashes idx).toNat) ha he (by omega) h4 k4 v4_10 v4_13 v4_7 v4_17 v4_14 v4_11 v4_6 v4_5
    obtain ⟨u6,s6,h6,p6,b6,k6,v6_10,v6_13,v6_7,v6_17,v6_14,v6_11,v6_5⟩ := runBump (idx:=idx+1) (acc:=acc+(a.slashes idx).toNat+(a.slashes (idx+1)).toNat) ha he (by omega) h5 k5 v5_10 v5_13 v5_7 v5_17 v5_14 v5_11 v5_5
    rw [ite_eq_left (by omega)] at h6
    have o6 : s6.mem = m := by rw [b6,b5,b4,b3,b2,b1,orig]
    obtain ⟨u7,s7,h7,p7,b7,k7,v7_10,v7_13,v7_7,v7_17,v7_14,v7_11,v7_6,v7_5⟩ := runRecent (idx:=idx+2) (acc:=acc+(a.slashes idx).toNat+(a.slashes (idx+1)).toNat) ha he o6 (by omega) (by omega) h6 k6 v6_10 v6_13 v6_7 v6_17 v6_14 v6_11 v6_5
    by_cases c7 : 2^64 ≤ acc+(a.slashes idx).toNat+(a.slashes (idx+1)).toNat+(a.slashes (idx+2)).toNat
    · rw [ite_eq_left c7] at h7
      rw [ite_eq_left c7]
      have ge : 2^64 ≤ scaled a := by have := rawLe a;omega
      rw [scaledEnd,ite_eq_left ge]
      have bad : ¬safe a := fun h => Nat.not_lt.mpr ge h.2
      obtain ⟨u8,s8,h8,p8,b8,k8,v8_10⟩ := runInvalid ha he h7 k7 v7_13
      have o7 : s7.mem = m := by rw [b7,b6,b5,b4,b3,b2,b1,orig]
      rw [o7] at b8
      obtain ⟨fr,res⟩ := overflow he en bad b8
      exact ⟨u8,s8,h8,p1.join (p2.join (p3.join (p4.join (p5.join (p6.join (p7.join (p8))))))),fr,k8,by rw [v8_10];exact res⟩
    rw [ite_eq_right c7] at h7
    rw [ite_eq_right c7]
    obtain ⟨u8,s8,h8,p8,b8,k8,v8_10,v8_13,v8_7,v8_17,v8_14,v8_11,v8_5⟩ := runStoreSum (idx:=idx+2) (acc:=acc+(a.slashes idx).toNat+(a.slashes (idx+1)).toNat) ha he (by omega) h7 k7 v7_10 v7_13 v7_7 v7_17 v7_14 v7_11 v7_6 v7_5
    obtain ⟨u9,s9,h9,p9,b9,k9,v9_10,v9_13,v9_7,v9_17,v9_14,v9_11,v9_5⟩ := runBump (idx:=idx+2) (acc:=acc+(a.slashes idx).toNat+(a.slashes (idx+1)).toNat+(a.slashes (idx+2)).toNat) ha he (by omega) h8 k8 v8_10 v8_13 v8_7 v8_17 v8_14 v8_11 v8_5
    rw [ite_eq_left (by omega)] at h9
    have o9 : s9.mem = m := by rw [b9,b8,b7,b6,b5,b4,b3,b2,b1,orig]
    obtain ⟨u10,s10,h10,p10,b10,k10,v10_10,v10_13,v10_7,v10_17,v10_14,v10_11,v10_6,v10_5⟩ := runRecent (idx:=idx+3) (acc:=acc+(a.slashes idx).toNat+(a.slashes (idx+1)).toNat+(a.slashes (idx+2)).toNat) ha he o9 (by omega) (by omega) h9 k9 v9_10 v9_13 v9_7 v9_17 v9_14 v9_11 v9_5
    by_cases c10 : 2^64 ≤ acc+(a.slashes idx).toNat+(a.slashes (idx+1)).toNat+(a.slashes (idx+2)).toNat+(a.slashes (idx+3)).toNat
    · rw [ite_eq_left c10] at h10
      rw [ite_eq_left c10]
      have ge : 2^64 ≤ scaled a := by have := rawLe a;omega
      rw [scaledEnd,ite_eq_left ge]
      have bad : ¬safe a := fun h => Nat.not_lt.mpr ge h.2
      obtain ⟨u11,s11,h11,p11,b11,k11,v11_10⟩ := runInvalid ha he h10 k10 v10_13
      have o10 : s10.mem = m := by rw [b10,b9,b8,b7,b6,b5,b4,b3,b2,b1,orig]
      rw [o10] at b11
      obtain ⟨fr,res⟩ := overflow he en bad b11
      exact ⟨u11,s11,h11,p1.join (p2.join (p3.join (p4.join (p5.join (p6.join (p7.join (p8.join (p9.join (p10.join (p11)))))))))),fr,k11,by rw [v11_10];exact res⟩
    rw [ite_eq_right c10] at h10
    rw [ite_eq_right c10]
    obtain ⟨u11,s11,h11,p11,b11,k11,v11_10,v11_13,v11_7,v11_17,v11_14,v11_11,v11_5⟩ := runStoreSum (idx:=idx+3) (acc:=acc+(a.slashes idx).toNat+(a.slashes (idx+1)).toNat+(a.slashes (idx+2)).toNat) ha he (by omega) h10 k10 v10_10 v10_13 v10_7 v10_17 v10_14 v10_11 v10_6 v10_5
    obtain ⟨u12,s12,h12,p12,b12,k12,v12_10,v12_13,v12_7,v12_17,v12_14,v12_11,v12_5⟩ := runBump (idx:=idx+3) (acc:=acc+(a.slashes idx).toNat+(a.slashes (idx+1)).toNat+(a.slashes (idx+2)).toNat+(a.slashes (idx+3)).toNat) ha he (by omega) h11 k11 v11_10 v11_13 v11_7 v11_17 v11_14 v11_11 v11_5
    have o12 : s12.mem = m := by rw [b12,b11,b10,b9,b8,b7,b6,b5,b4,b3,b2,b1,orig]
    obtain ⟨u13,s13,h13,p13,b13,k13,res⟩ := ih (idx:=idx+4) (acc:=acc+(a.slashes idx).toNat+(a.slashes (idx+1)).toNat+(a.slashes (idx+2)).toNat+(a.slashes (idx+3)).toNat) (by omega) (by omega) (by omega) o12 h12 k12 v12_10 v12_13 v12_7 v12_17 v12_14 v12_11 v12_5
    exact ⟨u13,s13,h13,p1.join (p2.join (p3.join (p4.join (p5.join (p6.join (p7.join (p8.join (p9.join (p10.join (p11.join (p12.join (p13)))))))))))),b13,k13,res⟩

end Lantern.Proofs.RISCV64.ProcessSlashings

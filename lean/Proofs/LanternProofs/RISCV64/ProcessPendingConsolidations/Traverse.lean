import LanternProofs.RISCV64.ProcessPendingConsolidations.Choose
import LanternProofs.ConsolidationsSchedule
import LanternProofs.ConsolidationsFold
import LanternProofs.RISCV64.ProcessPendingConsolidations.Close

noncomputable section
namespace Lantern.Proofs.RISCV64.ProcessPendingConsolidations

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ProcessPendingConsolidations
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.ProcessPendingConsolidations

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Mode}


variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)

variable {xs : Array UInt64}

variable {path : Tape}

theorem traverseAll (ha : admitted e m a) (he : Entry m a)
    {ys : Array UInt64} {err : Nat} (hist : Pass a idx xs k ys err)
    (fuel : idx+n = a.count) (read : Progress m a s.mem xs)
    (h : Ready e a.mode 48 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (ticket a idx))
    (g12 : s.reg 12 = addr (a.count - idx))
    (g13 : s.reg 13 = addr (a.out))
    (g14 : s.reg 14 = addr (following a))
    (g28 : s.reg 28 = addr (queueField a))
    (g7 : s.reg 7 = addr (field a)) :
    ∃ v t, Ready e a.mode (returnAt (lastFor err)) v t ∧
      Segment e u s v t (eventsLog e a (scan a n idx xs)) ∧
      Unchanged m a t.mem ∧
      Held e t ∧
      Stored a ys t.mem ∧
      Remaining a (if err = 0 then k else 0) t.mem ∧
      HoldsU64 t.mem a.out err ∧
      t.reg 10 = addr (0) := by
  induction hist generalizing n u s with
  | @done xs =>
    have hz : n = 0 := by omega
    subst n
    rw [scan]
    obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_11,v1_12,v1_13,v1_14,v1_28,v1_7⟩ := runTest ha he h keep g10 g11 g12 g13 g14 g28 g7
    rw [ite_eq_left (by omega)] at h1
    have read1 : Progress m a s1.mem xs := by rw [b1];exact read
    obtain ⟨u2,s2,h2,p2,b2,k2,xsDone,qDone,output,st⟩ := closeAll ha he read1 (by omega) h1 k1 v1_10 v1_11 v1_12 v1_13 v1_14 v1_28 v1_7
    exact ⟨u2,s2,h2,p1.join (p2),b2,k2,xsDone,qDone,output,st⟩
  | @stop idx xs hi no waitFor =>
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    rw [scan]
    obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_11,v1_12,v1_13,v1_14,v1_28,v1_7⟩ := runTest ha he h keep g10 g11 g12 g13 g14 g28 g7
    rw [ite_eq_right (by omega)] at h1
    have read1 : Progress m a s1.mem xs := by rw [b1];exact read
    obtain ⟨u2,s2,h2,p2,b2,k2,v2_10,v2_11,v2_12,v2_13,v2_14,v2_28,v2_7,v2_17,v2_5⟩ := runSlashed ha he read1 hi h1 k1 v1_10 v1_11 v1_12 v1_13 v1_14 v1_28 v1_7
    have ns : slashed a idx ≠ true := by simp [no]
    rw [ite_eq_right ns] at h2 ⊢
    have read2 : Progress m a s2.mem xs := by rw [b2,b1];exact read
    obtain ⟨u3,s3,h3,p3,b3,k3,v3_10,v3_11,v3_12,v3_13,v3_14,v3_28,v3_7,v3_17,v3_5⟩ := runFuture ha he read2 hi h2 k2 v2_10 v2_11 v2_12 v2_13 v2_14 v2_28 v2_7 v2_17 v2_5
    rw [ite_eq_left waitFor] at h3 ⊢
    have read3 : Progress m a s3.mem xs := by rw [b3,b2,b1];exact read
    obtain ⟨u4,s4,h4,p4,b4,k4,xsDone,qDone,output,st⟩ := closeAll ha he read3 (by omega) h3 k3 v3_10 v3_11 v3_12 v3_13 v3_14 v3_28 v3_7
    exact ⟨u4,s4,h4,p1.join (p2.join (p3.join (p4))),b4,k4,xsDone,qDone,output,st⟩
  | @skip idx xs k ys err hi sl tail ih =>
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    rw [scan]
    obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_11,v1_12,v1_13,v1_14,v1_28,v1_7⟩ := runTest ha he h keep g10 g11 g12 g13 g14 g28 g7
    rw [ite_eq_right (by omega)] at h1
    have read1 : Progress m a s1.mem xs := by rw [b1];exact read
    obtain ⟨u2,s2,h2,p2,b2,k2,v2_10,v2_11,v2_12,v2_13,v2_14,v2_28,v2_7,v2_17,v2_5⟩ := runSlashed ha he read1 hi h1 k1 v1_10 v1_11 v1_12 v1_13 v1_14 v1_28 v1_7
    rw [ite_eq_left sl] at h2 ⊢
    obtain ⟨u3,s3,h3,p3,b3,k3,v3_10,v3_11,v3_12,v3_13,v3_14,v3_28,v3_7⟩ := runNext ha he hi h2 k2 v2_10 v2_11 v2_12 v2_13 v2_14 v2_28 v2_7
    have read3 : Progress m a s3.mem xs := by rw [b3,b2,b1];exact read
    obtain ⟨u4,s4,h4,p4,b4,k4,xsDone,qDone,output,st⟩ := ih (n:=n) (by omega) read3 h3 k3 v3_10 v3_11 v3_12 v3_13 v3_14 v3_28 v3_7
    exact ⟨u4,s4,h4,p1.join (p2.join (p3.join (p4))),b4,k4,xsDone,qDone,output,st⟩
  | @same idx xs k ys err hi no due eq tail ih =>
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    rw [scan]
    obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_11,v1_12,v1_13,v1_14,v1_28,v1_7⟩ := runTest ha he h keep g10 g11 g12 g13 g14 g28 g7
    rw [ite_eq_right (by omega)] at h1
    have read1 : Progress m a s1.mem xs := by rw [b1];exact read
    obtain ⟨u2,s2,h2,p2,b2,k2,v2_10,v2_11,v2_12,v2_13,v2_14,v2_28,v2_7,v2_17,v2_5⟩ := runSlashed ha he read1 hi h1 k1 v1_10 v1_11 v1_12 v1_13 v1_14 v1_28 v1_7
    have ns : slashed a idx ≠ true := by simp [no]
    rw [ite_eq_right ns] at h2 ⊢
    have read2 : Progress m a s2.mem xs := by rw [b2,b1];exact read
    obtain ⟨u3,s3,h3,p3,b3,k3,v3_10,v3_11,v3_12,v3_13,v3_14,v3_28,v3_7,v3_17,v3_5⟩ := runFuture ha he read2 hi h2 k2 v2_10 v2_11 v2_12 v2_13 v2_14 v2_28 v2_7 v2_17 v2_5
    rw [ite_eq_right (Nat.not_lt.mpr due)] at h3 ⊢
    have read3 : Progress m a s3.mem xs := by rw [b3,b2,b1];exact read
    obtain ⟨u4,s4,h4,p4,b4,k4,v4_10,v4_11,v4_12,v4_13,v4_14,v4_28,v4_7,v4_17,v4_5,v4_15⟩ := runAlias ha he read3 hi h3 k3 v3_10 v3_11 v3_12 v3_13 v3_14 v3_28 v3_7 v3_17 v3_5
    rw [ite_eq_left eq] at h4 ⊢
    obtain ⟨u5,s5,h5,p5,b5,k5,v5_10,v5_11,v5_12,v5_13,v5_14,v5_28,v5_7⟩ := runNext ha he hi h4 k4 v4_10 v4_11 v4_12 v4_13 v4_14 v4_28 v4_7
    have read5 : Progress m a s5.mem xs := by rw [b5,b4,b3,b2,b1];exact read
    obtain ⟨u6,s6,h6,p6,b6,k6,xsDone,qDone,output,st⟩ := ih (n:=n) (by omega) read5 h5 k5 v5_10 v5_11 v5_12 v5_13 v5_14 v5_28 v5_7
    exact ⟨u6,s6,h6,p1.join (p2.join (p3.join (p4.join (p5.join (p6))))),b6,k6,xsDone,qDone,output,st⟩
  | @move idx xs k ys err hi no due ne ok tail ih =>
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    rw [scan]
    obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_11,v1_12,v1_13,v1_14,v1_28,v1_7⟩ := runTest ha he h keep g10 g11 g12 g13 g14 g28 g7
    rw [ite_eq_right (by omega)] at h1
    have read1 : Progress m a s1.mem xs := by rw [b1];exact read
    obtain ⟨u2,s2,h2,p2,b2,k2,v2_10,v2_11,v2_12,v2_13,v2_14,v2_28,v2_7,v2_17,v2_5⟩ := runSlashed ha he read1 hi h1 k1 v1_10 v1_11 v1_12 v1_13 v1_14 v1_28 v1_7
    have ns : slashed a idx ≠ true := by simp [no]
    rw [ite_eq_right ns] at h2 ⊢
    have read2 : Progress m a s2.mem xs := by rw [b2,b1];exact read
    obtain ⟨u3,s3,h3,p3,b3,k3,v3_10,v3_11,v3_12,v3_13,v3_14,v3_28,v3_7,v3_17,v3_5⟩ := runFuture ha he read2 hi h2 k2 v2_10 v2_11 v2_12 v2_13 v2_14 v2_28 v2_7 v2_17 v2_5
    rw [ite_eq_right (Nat.not_lt.mpr due)] at h3 ⊢
    have read3 : Progress m a s3.mem xs := by rw [b3,b2,b1];exact read
    obtain ⟨u4,s4,h4,p4,b4,k4,v4_10,v4_11,v4_12,v4_13,v4_14,v4_28,v4_7,v4_17,v4_5,v4_15⟩ := runAlias ha he read3 hi h3 k3 v3_10 v3_11 v3_12 v3_13 v3_14 v3_28 v3_7 v3_17 v3_5
    rw [ite_eq_right ne] at h4 ⊢
    have read4 : Progress m a s4.mem xs := by rw [b4,b3,b2,b1];exact read
    obtain ⟨u5,s5,h5,p5,b5,k5,v5_10,v5_11,v5_12,v5_13,v5_14,v5_28,v5_7,v5_17,v5_15,v5_5⟩ := chooseAmount ha he read4 hi h4 k4 v4_10 v4_11 v4_12 v4_13 v4_14 v4_28 v4_7 v4_17 v4_5 v4_15
    have read5 : Progress m a s5.mem xs := by rw [b5,b4,b3,b2,b1];exact read
    obtain ⟨u6,s6,h6,p6,b6,k6,v6_10,v6_11,v6_12,v6_13,v6_14,v6_28,v6_7,v6_17,v6_15,v6_5,v6_16⟩ := runAdd ha he read5 hi h5 k5 v5_10 v5_11 v5_12 v5_13 v5_14 v5_28 v5_7 v5_17 v5_15 v5_5
    rw [ite_eq_right (Nat.not_le.mpr ok)] at h6 ⊢
    simp only [eventsLog,List.flatMap_cons,List.flatMap_append]
    have read6 : Progress m a s6.mem xs := by rw [b6,b5,b4,b3,b2,b1];exact read
    obtain ⟨u7,s7,h7,p7,b7,k7,v7_10,v7_11,v7_12,v7_13,v7_14,v7_28,v7_7,v7_17,v7_15,v7_5⟩ := runCredit ha he hi ok h6 k6 v6_10 v6_11 v6_12 v6_13 v6_14 v6_28 v6_7 v6_17 v6_15 v6_5 v6_16
    obtain ⟨u8,s8,h8,p8,b8,k8,v8_10,v8_11,v8_12,v8_13,v8_14,v8_28,v8_7,v8_17,v8_15,v8_5,v8_16⟩ := runReload ha he (debitRead he read6 hi ne b7) hi h7 k7 v7_10 v7_11 v7_12 v7_13 v7_14 v7_28 v7_7 v7_17 v7_15 v7_5
    obtain ⟨u9,s9,h9,p9,b9,k9,v9_10,v9_11,v9_12,v9_13,v9_14,v9_28,v9_7⟩ := runDebit ha he hi h8 k8 v8_10 v8_11 v8_12 v8_13 v8_14 v8_28 v8_7 v8_17 v8_15 v8_5 v8_16
    rw [b8] at b9
    have read9 := transfer he read6 hi ne b7 b9
    obtain ⟨u10,s10,h10,p10,b10,k10,v10_10,v10_11,v10_12,v10_13,v10_14,v10_28,v10_7⟩ := runNext ha he hi h9 k9 v9_10 v9_11 v9_12 v9_13 v9_14 v9_28 v9_7
    have read10 : Progress m a s10.mem (transferred a idx xs) := by rw [b10];exact read9
    obtain ⟨u11,s11,h11,p11,b11,k11,xsDone,qDone,output,st⟩ := ih (n:=n) (by omega) read10 h10 k10 v10_10 v10_11 v10_12 v10_13 v10_14 v10_28 v10_7
    exact ⟨u11,s11,h11,p1.join (p2.join (p3.join (p4.join (p5.join (p6.join (p7.join (p8.join (p9.join (p10.join (p11)))))))))),b11,k11,xsDone,qDone,output,st⟩
  | @overflow idx xs hi no due ne bad =>
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    rw [scan]
    obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_11,v1_12,v1_13,v1_14,v1_28,v1_7⟩ := runTest ha he h keep g10 g11 g12 g13 g14 g28 g7
    rw [ite_eq_right (by omega)] at h1
    have read1 : Progress m a s1.mem xs := by rw [b1];exact read
    obtain ⟨u2,s2,h2,p2,b2,k2,v2_10,v2_11,v2_12,v2_13,v2_14,v2_28,v2_7,v2_17,v2_5⟩ := runSlashed ha he read1 hi h1 k1 v1_10 v1_11 v1_12 v1_13 v1_14 v1_28 v1_7
    have ns : slashed a idx ≠ true := by simp [no]
    rw [ite_eq_right ns] at h2 ⊢
    have read2 : Progress m a s2.mem xs := by rw [b2,b1];exact read
    obtain ⟨u3,s3,h3,p3,b3,k3,v3_10,v3_11,v3_12,v3_13,v3_14,v3_28,v3_7,v3_17,v3_5⟩ := runFuture ha he read2 hi h2 k2 v2_10 v2_11 v2_12 v2_13 v2_14 v2_28 v2_7 v2_17 v2_5
    rw [ite_eq_right (Nat.not_lt.mpr due)] at h3 ⊢
    have read3 : Progress m a s3.mem xs := by rw [b3,b2,b1];exact read
    obtain ⟨u4,s4,h4,p4,b4,k4,v4_10,v4_11,v4_12,v4_13,v4_14,v4_28,v4_7,v4_17,v4_5,v4_15⟩ := runAlias ha he read3 hi h3 k3 v3_10 v3_11 v3_12 v3_13 v3_14 v3_28 v3_7 v3_17 v3_5
    rw [ite_eq_right ne] at h4 ⊢
    have read4 : Progress m a s4.mem xs := by rw [b4,b3,b2,b1];exact read
    obtain ⟨u5,s5,h5,p5,b5,k5,v5_10,v5_11,v5_12,v5_13,v5_14,v5_28,v5_7,v5_17,v5_15,v5_5⟩ := chooseAmount ha he read4 hi h4 k4 v4_10 v4_11 v4_12 v4_13 v4_14 v4_28 v4_7 v4_17 v4_5 v4_15
    have read5 : Progress m a s5.mem xs := by rw [b5,b4,b3,b2,b1];exact read
    obtain ⟨u6,s6,h6,p6,b6,k6,v6_10,v6_11,v6_12,v6_13,v6_14,v6_28,v6_7,v6_17,v6_15,v6_5,v6_16⟩ := runAdd ha he read5 hi h5 k5 v5_10 v5_11 v5_12 v5_13 v5_14 v5_28 v5_7 v5_17 v5_15 v5_5
    rw [ite_eq_left bad] at h6 ⊢
    simp only [eventsLog,List.flatMap_cons,List.flatMap_append]
    obtain ⟨u7,s7,h7,p7,b7,k7,v7_10⟩ := runInvalid ha he h6 k6 v6_13
    rw [b6] at b7
    obtain ⟨stored,remq,fr⟩ := Lantern.Proofs.ProcessPendingConsolidations.finish he read5.stored (read5.remaining he) read5.frame b7
    exact ⟨u7,s7,h7,p1.join (p2.join (p3.join (p4.join (p5.join (p6.join (p7)))))),fr,k7,stored,remq,⟨b7.value ▸ GetEligibleValidatorIndices.u64At_lt _ _,b7.value⟩,v7_10⟩

end Lantern.Proofs.RISCV64.ProcessPendingConsolidations

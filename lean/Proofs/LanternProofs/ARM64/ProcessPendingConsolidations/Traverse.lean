import LanternProofs.ARM64.ProcessPendingConsolidations.Choose
import LanternProofs.ConsolidationsSchedule
import LanternProofs.ConsolidationsFold
import LanternProofs.ARM64.ProcessPendingConsolidations.Close

namespace Lantern.Proofs.ARM64.ProcessPendingConsolidations

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.ProcessPendingConsolidations
open Lantern.Proofs.ProcessPendingConsolidations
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

variable {xs : Array UInt64}
variable {j : Nat}

variable {path : Tape}

theorem traverseAll (ha : admitted e m a) (he : Entry m a)
    {ys : Array UInt64} {err : Nat} (hist : Pass a idx xs k ys err)
    (fuel : idx+n = a.count) (read : Progress m a s.mem.read8 xs)
    (h : Ready e 12 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (ticket a idx))
    (g2 : get s 2 = addr (a.count - idx))
    (g3 : get s 3 = addr (a.out))
    (g4 : get s 4 = addr (following a))
    (g11 : get s 11 = addr (queueField a))
    (g10 : get s 10 = addr (field a)) :
    ∃ t, Ready e (returnAt (lastFor err)) t ∧
      Segment e s t (eventsLog e a (scan a n idx xs)) ∧
      Unchanged m a t.mem.read8 ∧
      Stored a ys t.mem.read8 ∧
      Remaining a (if err = 0 then k else 0) t.mem.read8 ∧
      HoldsU64 t.mem.read8 a.out err ∧
      get t 0 = addr (0) := by
  induction hist generalizing n s with
  | @done xs =>
    have hz : n = 0 := by omega
    subst n
    rw [scan]
    obtain ⟨s1,h1,p1,b1,v1_0,v1_1,v1_2,v1_3,v1_4,v1_11,v1_10⟩ := runTest ha he h g0 g1 g2 g3 g4 g11 g10
    rw [ite_eq_left (by omega)] at h1
    have read1 : Progress m a s1.mem.read8 xs := by rw [b1];exact read
    obtain ⟨s2,h2,p2,b2,xsDone,qDone,output,st⟩ := closeAll ha he read1 (by omega) h1 v1_0 v1_1 v1_2 v1_3 v1_4 v1_11 v1_10
    exact ⟨s2,h2,p1.join (p2),b2,xsDone,qDone,output,st⟩
  | @stop idx xs hi no waitFor =>
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    rw [scan]
    obtain ⟨s1,h1,p1,b1,v1_0,v1_1,v1_2,v1_3,v1_4,v1_11,v1_10⟩ := runTest ha he h g0 g1 g2 g3 g4 g11 g10
    rw [ite_eq_right (by omega)] at h1
    have read1 : Progress m a s1.mem.read8 xs := by rw [b1];exact read
    obtain ⟨s2,h2,p2,b2,v2_0,v2_1,v2_2,v2_3,v2_4,v2_11,v2_10,v2_7,v2_8⟩ := runSlashed ha he read1 hi h1 v1_0 v1_1 v1_2 v1_3 v1_4 v1_11 v1_10
    have ns : slashed a idx ≠ true := by simp [no]
    rw [ite_eq_right ns] at h2 ⊢
    have read2 : Progress m a s2.mem.read8 xs := by rw [b2,b1];exact read
    obtain ⟨s3,h3,p3,b3,v3_0,v3_1,v3_2,v3_3,v3_4,v3_11,v3_10,v3_7,v3_8⟩ := runFuture ha he read2 hi h2 v2_0 v2_1 v2_2 v2_3 v2_4 v2_11 v2_10 v2_7 v2_8
    rw [ite_eq_left waitFor] at h3 ⊢
    have read3 : Progress m a s3.mem.read8 xs := by rw [b3,b2,b1];exact read
    obtain ⟨s4,h4,p4,b4,xsDone,qDone,output,st⟩ := closeAll ha he read3 (by omega) h3 v3_0 v3_1 v3_2 v3_3 v3_4 v3_11 v3_10
    exact ⟨s4,h4,p1.join (p2.join (p3.join (p4))),b4,xsDone,qDone,output,st⟩
  | @skip idx xs k ys err hi sl tail ih =>
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    rw [scan]
    obtain ⟨s1,h1,p1,b1,v1_0,v1_1,v1_2,v1_3,v1_4,v1_11,v1_10⟩ := runTest ha he h g0 g1 g2 g3 g4 g11 g10
    rw [ite_eq_right (by omega)] at h1
    have read1 : Progress m a s1.mem.read8 xs := by rw [b1];exact read
    obtain ⟨s2,h2,p2,b2,v2_0,v2_1,v2_2,v2_3,v2_4,v2_11,v2_10,v2_7,v2_8⟩ := runSlashed ha he read1 hi h1 v1_0 v1_1 v1_2 v1_3 v1_4 v1_11 v1_10
    rw [ite_eq_left sl] at h2 ⊢
    obtain ⟨s3,h3,p3,b3,v3_0,v3_1,v3_2,v3_3,v3_4,v3_11,v3_10⟩ := runNext ha he hi h2 v2_0 v2_1 v2_2 v2_3 v2_4 v2_11 v2_10
    have read3 : Progress m a s3.mem.read8 xs := by rw [b3,b2,b1];exact read
    obtain ⟨s4,h4,p4,b4,xsDone,qDone,output,st⟩ := ih (n:=n) (by omega) read3 h3 v3_0 v3_1 v3_2 v3_3 v3_4 v3_11 v3_10
    exact ⟨s4,h4,p1.join (p2.join (p3.join (p4))),b4,xsDone,qDone,output,st⟩
  | @same idx xs k ys err hi no due eq tail ih =>
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    rw [scan]
    obtain ⟨s1,h1,p1,b1,v1_0,v1_1,v1_2,v1_3,v1_4,v1_11,v1_10⟩ := runTest ha he h g0 g1 g2 g3 g4 g11 g10
    rw [ite_eq_right (by omega)] at h1
    have read1 : Progress m a s1.mem.read8 xs := by rw [b1];exact read
    obtain ⟨s2,h2,p2,b2,v2_0,v2_1,v2_2,v2_3,v2_4,v2_11,v2_10,v2_7,v2_8⟩ := runSlashed ha he read1 hi h1 v1_0 v1_1 v1_2 v1_3 v1_4 v1_11 v1_10
    have ns : slashed a idx ≠ true := by simp [no]
    rw [ite_eq_right ns] at h2 ⊢
    have read2 : Progress m a s2.mem.read8 xs := by rw [b2,b1];exact read
    obtain ⟨s3,h3,p3,b3,v3_0,v3_1,v3_2,v3_3,v3_4,v3_11,v3_10,v3_7,v3_8⟩ := runFuture ha he read2 hi h2 v2_0 v2_1 v2_2 v2_3 v2_4 v2_11 v2_10 v2_7 v2_8
    rw [ite_eq_right (Nat.not_lt.mpr due)] at h3 ⊢
    have read3 : Progress m a s3.mem.read8 xs := by rw [b3,b2,b1];exact read
    obtain ⟨s4,h4,p4,b4,v4_0,v4_1,v4_2,v4_3,v4_4,v4_11,v4_10,v4_7,v4_8,v4_5⟩ := runAlias ha he read3 hi h3 v3_0 v3_1 v3_2 v3_3 v3_4 v3_11 v3_10 v3_7 v3_8
    rw [ite_eq_left eq] at h4 ⊢
    obtain ⟨s5,h5,p5,b5,v5_0,v5_1,v5_2,v5_3,v5_4,v5_11,v5_10⟩ := runNext ha he hi h4 v4_0 v4_1 v4_2 v4_3 v4_4 v4_11 v4_10
    have read5 : Progress m a s5.mem.read8 xs := by rw [b5,b4,b3,b2,b1];exact read
    obtain ⟨s6,h6,p6,b6,xsDone,qDone,output,st⟩ := ih (n:=n) (by omega) read5 h5 v5_0 v5_1 v5_2 v5_3 v5_4 v5_11 v5_10
    exact ⟨s6,h6,p1.join (p2.join (p3.join (p4.join (p5.join (p6))))),b6,xsDone,qDone,output,st⟩
  | @move idx xs k ys err hi no due ne ok tail ih =>
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    rw [scan]
    obtain ⟨s1,h1,p1,b1,v1_0,v1_1,v1_2,v1_3,v1_4,v1_11,v1_10⟩ := runTest ha he h g0 g1 g2 g3 g4 g11 g10
    rw [ite_eq_right (by omega)] at h1
    have read1 : Progress m a s1.mem.read8 xs := by rw [b1];exact read
    obtain ⟨s2,h2,p2,b2,v2_0,v2_1,v2_2,v2_3,v2_4,v2_11,v2_10,v2_7,v2_8⟩ := runSlashed ha he read1 hi h1 v1_0 v1_1 v1_2 v1_3 v1_4 v1_11 v1_10
    have ns : slashed a idx ≠ true := by simp [no]
    rw [ite_eq_right ns] at h2 ⊢
    have read2 : Progress m a s2.mem.read8 xs := by rw [b2,b1];exact read
    obtain ⟨s3,h3,p3,b3,v3_0,v3_1,v3_2,v3_3,v3_4,v3_11,v3_10,v3_7,v3_8⟩ := runFuture ha he read2 hi h2 v2_0 v2_1 v2_2 v2_3 v2_4 v2_11 v2_10 v2_7 v2_8
    rw [ite_eq_right (Nat.not_lt.mpr due)] at h3 ⊢
    have read3 : Progress m a s3.mem.read8 xs := by rw [b3,b2,b1];exact read
    obtain ⟨s4,h4,p4,b4,v4_0,v4_1,v4_2,v4_3,v4_4,v4_11,v4_10,v4_7,v4_8,v4_5⟩ := runAlias ha he read3 hi h3 v3_0 v3_1 v3_2 v3_3 v3_4 v3_11 v3_10 v3_7 v3_8
    rw [ite_eq_right ne] at h4 ⊢
    have read4 : Progress m a s4.mem.read8 xs := by rw [b4,b3,b2,b1];exact read
    obtain ⟨s5,h5,p5,b5,v5_0,v5_1,v5_2,v5_3,v5_4,v5_11,v5_10,v5_7,v5_5,v5_8⟩ := chooseAmount ha he read4 hi h4 v4_0 v4_1 v4_2 v4_3 v4_4 v4_11 v4_10 v4_7 v4_8 v4_5
    have read5 : Progress m a s5.mem.read8 xs := by rw [b5,b4,b3,b2,b1];exact read
    obtain ⟨s6,h6,p6,b6,v6_0,v6_1,v6_2,v6_3,v6_4,v6_11,v6_10,v6_7,v6_5,v6_8,v6_6⟩ := runAdd ha he read5 hi h5 v5_0 v5_1 v5_2 v5_3 v5_4 v5_11 v5_10 v5_7 v5_5 v5_8
    rw [ite_eq_right (Nat.not_le.mpr ok)] at h6 ⊢
    simp only [eventsLog,List.flatMap_cons,List.flatMap_append]
    have read6 : Progress m a s6.mem.read8 xs := by rw [b6,b5,b4,b3,b2,b1];exact read
    obtain ⟨s7,h7,p7,b7,v7_0,v7_1,v7_2,v7_3,v7_4,v7_11,v7_10,v7_7,v7_5,v7_8⟩ := runCredit ha he hi ok h6 v6_0 v6_1 v6_2 v6_3 v6_4 v6_11 v6_10 v6_7 v6_5 v6_8 v6_6
    obtain ⟨s8,h8,p8,b8,v8_0,v8_1,v8_2,v8_3,v8_4,v8_11,v8_10,v8_7,v8_5,v8_8,v8_6⟩ := runReload ha he (debitRead he read6 hi ne b7) hi h7 v7_0 v7_1 v7_2 v7_3 v7_4 v7_11 v7_10 v7_7 v7_5 v7_8
    obtain ⟨s9,h9,p9,b9,v9_0,v9_1,v9_2,v9_3,v9_4,v9_11,v9_10⟩ := runDebit ha he hi h8 v8_0 v8_1 v8_2 v8_3 v8_4 v8_11 v8_10 v8_7 v8_5 v8_8 v8_6
    rw [b8] at b9
    have read9 := transfer he read6 hi ne b7 b9
    obtain ⟨s10,h10,p10,b10,v10_0,v10_1,v10_2,v10_3,v10_4,v10_11,v10_10⟩ := runNext ha he hi h9 v9_0 v9_1 v9_2 v9_3 v9_4 v9_11 v9_10
    have read10 : Progress m a s10.mem.read8 (transferred a idx xs) := by rw [b10];exact read9
    obtain ⟨s11,h11,p11,b11,xsDone,qDone,output,st⟩ := ih (n:=n) (by omega) read10 h10 v10_0 v10_1 v10_2 v10_3 v10_4 v10_11 v10_10
    exact ⟨s11,h11,p1.join (p2.join (p3.join (p4.join (p5.join (p6.join (p7.join (p8.join (p9.join (p10.join (p11)))))))))),b11,xsDone,qDone,output,st⟩
  | @overflow idx xs hi no due ne bad =>
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    rw [scan]
    obtain ⟨s1,h1,p1,b1,v1_0,v1_1,v1_2,v1_3,v1_4,v1_11,v1_10⟩ := runTest ha he h g0 g1 g2 g3 g4 g11 g10
    rw [ite_eq_right (by omega)] at h1
    have read1 : Progress m a s1.mem.read8 xs := by rw [b1];exact read
    obtain ⟨s2,h2,p2,b2,v2_0,v2_1,v2_2,v2_3,v2_4,v2_11,v2_10,v2_7,v2_8⟩ := runSlashed ha he read1 hi h1 v1_0 v1_1 v1_2 v1_3 v1_4 v1_11 v1_10
    have ns : slashed a idx ≠ true := by simp [no]
    rw [ite_eq_right ns] at h2 ⊢
    have read2 : Progress m a s2.mem.read8 xs := by rw [b2,b1];exact read
    obtain ⟨s3,h3,p3,b3,v3_0,v3_1,v3_2,v3_3,v3_4,v3_11,v3_10,v3_7,v3_8⟩ := runFuture ha he read2 hi h2 v2_0 v2_1 v2_2 v2_3 v2_4 v2_11 v2_10 v2_7 v2_8
    rw [ite_eq_right (Nat.not_lt.mpr due)] at h3 ⊢
    have read3 : Progress m a s3.mem.read8 xs := by rw [b3,b2,b1];exact read
    obtain ⟨s4,h4,p4,b4,v4_0,v4_1,v4_2,v4_3,v4_4,v4_11,v4_10,v4_7,v4_8,v4_5⟩ := runAlias ha he read3 hi h3 v3_0 v3_1 v3_2 v3_3 v3_4 v3_11 v3_10 v3_7 v3_8
    rw [ite_eq_right ne] at h4 ⊢
    have read4 : Progress m a s4.mem.read8 xs := by rw [b4,b3,b2,b1];exact read
    obtain ⟨s5,h5,p5,b5,v5_0,v5_1,v5_2,v5_3,v5_4,v5_11,v5_10,v5_7,v5_5,v5_8⟩ := chooseAmount ha he read4 hi h4 v4_0 v4_1 v4_2 v4_3 v4_4 v4_11 v4_10 v4_7 v4_8 v4_5
    have read5 : Progress m a s5.mem.read8 xs := by rw [b5,b4,b3,b2,b1];exact read
    obtain ⟨s6,h6,p6,b6,v6_0,v6_1,v6_2,v6_3,v6_4,v6_11,v6_10,v6_7,v6_5,v6_8,v6_6⟩ := runAdd ha he read5 hi h5 v5_0 v5_1 v5_2 v5_3 v5_4 v5_11 v5_10 v5_7 v5_5 v5_8
    rw [ite_eq_left bad] at h6 ⊢
    simp only [eventsLog,List.flatMap_cons,List.flatMap_append]
    obtain ⟨s7,h7,p7,b7,v7_0⟩ := runInvalid ha he h6 v6_3
    rw [b6] at b7
    obtain ⟨stored,remq,fr⟩ := Lantern.Proofs.ProcessPendingConsolidations.finish he read5.stored (read5.remaining he) read5.frame b7
    exact ⟨s7,h7,p1.join (p2.join (p3.join (p4.join (p5.join (p6.join (p7)))))),fr,stored,remq,⟨b7.value ▸ GetEligibleValidatorIndices.u64At_lt _ _,b7.value⟩,v7_0⟩

end Lantern.Proofs.ARM64.ProcessPendingConsolidations

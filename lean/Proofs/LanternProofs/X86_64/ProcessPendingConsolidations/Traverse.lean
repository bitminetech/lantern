import LanternProofs.X86_64.ProcessPendingConsolidations.Choose
import LanternProofs.ConsolidationsSchedule
import LanternProofs.ConsolidationsFold
import LanternProofs.X86_64.ProcessPendingConsolidations.Close

namespace Lantern.Proofs.X86_64.ProcessPendingConsolidations

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.ProcessPendingConsolidations
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.ProcessPendingConsolidations
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)

variable {xs : Array UInt64}
variable {j : Nat}

variable {path : Tape}

theorem traverseAll (ha : admitted e m a) (he : Entry m a)
    {ys : Array UInt64} {err : Nat} (hist : Pass a idx xs k ys err)
    (fuel : idx+n = a.count) (read : Progress m a s.mem.read xs)
    (h : Ready e a s 29)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (ticket a idx))
    (grdx : s.regs.get .rdx = addr (a.count - idx))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr8 : s.regs.get .r8 = addr (following a)) :
    ∃ t, Ready e a t (returnAt (lastFor err)) ∧
      Segment e s t (eventsLog e a (scan a n idx xs)) (eventsData e a (scan a n idx xs)) ∧
      Unchanged m a t.mem.read ∧
      Stored a ys t.mem.read ∧
      Remaining a (if err = 0 then k else 0) t.mem.read ∧
      HoldsU64 t.mem.read a.out err ∧
      t.regs.get .rax = addr (0) := by
  induction hist generalizing n s with
  | @done xs =>
    have hz : n = 0 := by omega
    subst n
    rw [scan]
    obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rsi,v1_rdx,v1_rcx,v1_r8⟩ := runTest ha he h grdi grsi grdx grcx gr8
    rw [ite_eq_left (by omega)] at h1
    have read1 : Progress m a s1.mem.read xs := by rw [b1];exact read
    obtain ⟨s2,h2,p2,b2,xsDone,qDone,output,st⟩ := closeAll ha he read1 (by omega) h1 v1_rdi v1_rsi v1_rdx v1_rcx v1_r8
    exact ⟨s2,h2,p1.join (p2),b2,xsDone,qDone,output,st⟩
  | @stop idx xs hi no waitFor =>
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    rw [scan]
    obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rsi,v1_rdx,v1_rcx,v1_r8⟩ := runTest ha he h grdi grsi grdx grcx gr8
    rw [ite_eq_right (by omega)] at h1
    have read1 : Progress m a s1.mem.read xs := by rw [b1];exact read
    obtain ⟨s2,h2,p2,b2,v2_rdi,v2_rsi,v2_rdx,v2_rcx,v2_r8,v2_r11,v2_rax⟩ := runSlashed ha he read1 hi h1 v1_rdi v1_rsi v1_rdx v1_rcx v1_r8
    have ns : slashed a idx ≠ true := by simp [no]
    rw [ite_eq_right ns] at h2 ⊢
    have read2 : Progress m a s2.mem.read xs := by rw [b2,b1];exact read
    obtain ⟨s3,h3,p3,b3,v3_rdi,v3_rsi,v3_rdx,v3_rcx,v3_r8,v3_r11,v3_rax⟩ := runFuture ha he read2 hi h2 v2_rdi v2_rsi v2_rdx v2_rcx v2_r8 v2_r11 v2_rax
    rw [ite_eq_left waitFor] at h3 ⊢
    have read3 : Progress m a s3.mem.read xs := by rw [b3,b2,b1];exact read
    obtain ⟨s4,h4,p4,b4,xsDone,qDone,output,st⟩ := closeAll ha he read3 (by omega) h3 v3_rdi v3_rsi v3_rdx v3_rcx v3_r8
    exact ⟨s4,h4,p1.join (p2.join (p3.join (p4))),b4,xsDone,qDone,output,st⟩
  | @skip idx xs k ys err hi sl tail ih =>
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    rw [scan]
    obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rsi,v1_rdx,v1_rcx,v1_r8⟩ := runTest ha he h grdi grsi grdx grcx gr8
    rw [ite_eq_right (by omega)] at h1
    have read1 : Progress m a s1.mem.read xs := by rw [b1];exact read
    obtain ⟨s2,h2,p2,b2,v2_rdi,v2_rsi,v2_rdx,v2_rcx,v2_r8,v2_r11,v2_rax⟩ := runSlashed ha he read1 hi h1 v1_rdi v1_rsi v1_rdx v1_rcx v1_r8
    rw [ite_eq_left sl] at h2 ⊢
    obtain ⟨s3,h3,p3,b3,v3_rdi,v3_rsi,v3_rdx,v3_rcx,v3_r8⟩ := runNext ha he hi h2 v2_rdi v2_rsi v2_rdx v2_rcx v2_r8
    have read3 : Progress m a s3.mem.read xs := by rw [b3,b2,b1];exact read
    obtain ⟨s4,h4,p4,b4,xsDone,qDone,output,st⟩ := ih (n:=n) (by omega) read3 h3 v3_rdi v3_rsi v3_rdx v3_rcx v3_r8
    exact ⟨s4,h4,p1.join (p2.join (p3.join (p4))),b4,xsDone,qDone,output,st⟩
  | @same idx xs k ys err hi no due eq tail ih =>
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    rw [scan]
    obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rsi,v1_rdx,v1_rcx,v1_r8⟩ := runTest ha he h grdi grsi grdx grcx gr8
    rw [ite_eq_right (by omega)] at h1
    have read1 : Progress m a s1.mem.read xs := by rw [b1];exact read
    obtain ⟨s2,h2,p2,b2,v2_rdi,v2_rsi,v2_rdx,v2_rcx,v2_r8,v2_r11,v2_rax⟩ := runSlashed ha he read1 hi h1 v1_rdi v1_rsi v1_rdx v1_rcx v1_r8
    have ns : slashed a idx ≠ true := by simp [no]
    rw [ite_eq_right ns] at h2 ⊢
    have read2 : Progress m a s2.mem.read xs := by rw [b2,b1];exact read
    obtain ⟨s3,h3,p3,b3,v3_rdi,v3_rsi,v3_rdx,v3_rcx,v3_r8,v3_r11,v3_rax⟩ := runFuture ha he read2 hi h2 v2_rdi v2_rsi v2_rdx v2_rcx v2_r8 v2_r11 v2_rax
    rw [ite_eq_right (Nat.not_lt.mpr due)] at h3 ⊢
    have read3 : Progress m a s3.mem.read xs := by rw [b3,b2,b1];exact read
    obtain ⟨s4,h4,p4,b4,v4_rdi,v4_rsi,v4_rdx,v4_rcx,v4_r8,v4_r11,v4_rax,v4_r9⟩ := runAlias ha he read3 hi h3 v3_rdi v3_rsi v3_rdx v3_rcx v3_r8 v3_r11 v3_rax
    rw [ite_eq_left eq] at h4 ⊢
    obtain ⟨s5,h5,p5,b5,v5_rdi,v5_rsi,v5_rdx,v5_rcx,v5_r8⟩ := runNext ha he hi h4 v4_rdi v4_rsi v4_rdx v4_rcx v4_r8
    have read5 : Progress m a s5.mem.read xs := by rw [b5,b4,b3,b2,b1];exact read
    obtain ⟨s6,h6,p6,b6,xsDone,qDone,output,st⟩ := ih (n:=n) (by omega) read5 h5 v5_rdi v5_rsi v5_rdx v5_rcx v5_r8
    exact ⟨s6,h6,p1.join (p2.join (p3.join (p4.join (p5.join (p6))))),b6,xsDone,qDone,output,st⟩
  | @move idx xs k ys err hi no due ne ok tail ih =>
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    rw [scan]
    obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rsi,v1_rdx,v1_rcx,v1_r8⟩ := runTest ha he h grdi grsi grdx grcx gr8
    rw [ite_eq_right (by omega)] at h1
    have read1 : Progress m a s1.mem.read xs := by rw [b1];exact read
    obtain ⟨s2,h2,p2,b2,v2_rdi,v2_rsi,v2_rdx,v2_rcx,v2_r8,v2_r11,v2_rax⟩ := runSlashed ha he read1 hi h1 v1_rdi v1_rsi v1_rdx v1_rcx v1_r8
    have ns : slashed a idx ≠ true := by simp [no]
    rw [ite_eq_right ns] at h2 ⊢
    have read2 : Progress m a s2.mem.read xs := by rw [b2,b1];exact read
    obtain ⟨s3,h3,p3,b3,v3_rdi,v3_rsi,v3_rdx,v3_rcx,v3_r8,v3_r11,v3_rax⟩ := runFuture ha he read2 hi h2 v2_rdi v2_rsi v2_rdx v2_rcx v2_r8 v2_r11 v2_rax
    rw [ite_eq_right (Nat.not_lt.mpr due)] at h3 ⊢
    have read3 : Progress m a s3.mem.read xs := by rw [b3,b2,b1];exact read
    obtain ⟨s4,h4,p4,b4,v4_rdi,v4_rsi,v4_rdx,v4_rcx,v4_r8,v4_r11,v4_rax,v4_r9⟩ := runAlias ha he read3 hi h3 v3_rdi v3_rsi v3_rdx v3_rcx v3_r8 v3_r11 v3_rax
    rw [ite_eq_right ne] at h4 ⊢
    have read4 : Progress m a s4.mem.read xs := by rw [b4,b3,b2,b1];exact read
    obtain ⟨s5,h5,p5,b5,v5_rdi,v5_rsi,v5_rdx,v5_rcx,v5_r8,v5_r11,v5_r9,v5_rax⟩ := chooseAmount ha he read4 hi h4 v4_rdi v4_rsi v4_rdx v4_rcx v4_r8 v4_r11 v4_rax v4_r9
    have read5 : Progress m a s5.mem.read xs := by rw [b5,b4,b3,b2,b1];exact read
    obtain ⟨s6,h6,p6,b6,v6_rdi,v6_rsi,v6_rdx,v6_rcx,v6_r8,v6_r11,v6_r9,v6_rax,v6_r10⟩ := runAdd ha he read5 hi h5 v5_rdi v5_rsi v5_rdx v5_rcx v5_r8 v5_r11 v5_r9 v5_rax
    rw [ite_eq_right (Nat.not_le.mpr ok)] at h6 ⊢
    simp only [eventsLog,eventsData,List.flatMap_cons,List.flatMap_append]
    have read6 : Progress m a s6.mem.read xs := by rw [b6,b5,b4,b3,b2,b1];exact read
    obtain ⟨s7,h7,p7,b7,v7_rdi,v7_rsi,v7_rdx,v7_rcx,v7_r8,v7_r11,v7_r9,v7_rax⟩ := runCredit ha he hi ok h6 v6_rdi v6_rsi v6_rdx v6_rcx v6_r8 v6_r11 v6_r9 v6_rax v6_r10
    obtain ⟨s8,h8,p8,b8,v8_rdi,v8_rsi,v8_rdx,v8_rcx,v8_r8,v8_r11,v8_r9,v8_rax,v8_r10⟩ := runReload ha he (debitRead he read6 hi ne b7) hi h7 v7_rdi v7_rsi v7_rdx v7_rcx v7_r8 v7_r11 v7_r9 v7_rax
    obtain ⟨s9,h9,p9,b9,v9_rdi,v9_rsi,v9_rdx,v9_rcx,v9_r8⟩ := runDebit ha he hi h8 v8_rdi v8_rsi v8_rdx v8_rcx v8_r8 v8_r11 v8_r9 v8_rax v8_r10
    rw [b8] at b9
    have read9 := transfer he read6 hi ne b7 b9
    obtain ⟨s10,h10,p10,b10,v10_rdi,v10_rsi,v10_rdx,v10_rcx,v10_r8⟩ := runNext ha he hi h9 v9_rdi v9_rsi v9_rdx v9_rcx v9_r8
    have read10 : Progress m a s10.mem.read (transferred a idx xs) := by rw [b10];exact read9
    obtain ⟨s11,h11,p11,b11,xsDone,qDone,output,st⟩ := ih (n:=n) (by omega) read10 h10 v10_rdi v10_rsi v10_rdx v10_rcx v10_r8
    exact ⟨s11,h11,p1.join (p2.join (p3.join (p4.join (p5.join (p6.join (p7.join (p8.join (p9.join (p10.join (p11)))))))))),b11,xsDone,qDone,output,st⟩
  | @overflow idx xs hi no due ne bad =>
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    rw [scan]
    obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rsi,v1_rdx,v1_rcx,v1_r8⟩ := runTest ha he h grdi grsi grdx grcx gr8
    rw [ite_eq_right (by omega)] at h1
    have read1 : Progress m a s1.mem.read xs := by rw [b1];exact read
    obtain ⟨s2,h2,p2,b2,v2_rdi,v2_rsi,v2_rdx,v2_rcx,v2_r8,v2_r11,v2_rax⟩ := runSlashed ha he read1 hi h1 v1_rdi v1_rsi v1_rdx v1_rcx v1_r8
    have ns : slashed a idx ≠ true := by simp [no]
    rw [ite_eq_right ns] at h2 ⊢
    have read2 : Progress m a s2.mem.read xs := by rw [b2,b1];exact read
    obtain ⟨s3,h3,p3,b3,v3_rdi,v3_rsi,v3_rdx,v3_rcx,v3_r8,v3_r11,v3_rax⟩ := runFuture ha he read2 hi h2 v2_rdi v2_rsi v2_rdx v2_rcx v2_r8 v2_r11 v2_rax
    rw [ite_eq_right (Nat.not_lt.mpr due)] at h3 ⊢
    have read3 : Progress m a s3.mem.read xs := by rw [b3,b2,b1];exact read
    obtain ⟨s4,h4,p4,b4,v4_rdi,v4_rsi,v4_rdx,v4_rcx,v4_r8,v4_r11,v4_rax,v4_r9⟩ := runAlias ha he read3 hi h3 v3_rdi v3_rsi v3_rdx v3_rcx v3_r8 v3_r11 v3_rax
    rw [ite_eq_right ne] at h4 ⊢
    have read4 : Progress m a s4.mem.read xs := by rw [b4,b3,b2,b1];exact read
    obtain ⟨s5,h5,p5,b5,v5_rdi,v5_rsi,v5_rdx,v5_rcx,v5_r8,v5_r11,v5_r9,v5_rax⟩ := chooseAmount ha he read4 hi h4 v4_rdi v4_rsi v4_rdx v4_rcx v4_r8 v4_r11 v4_rax v4_r9
    have read5 : Progress m a s5.mem.read xs := by rw [b5,b4,b3,b2,b1];exact read
    obtain ⟨s6,h6,p6,b6,v6_rdi,v6_rsi,v6_rdx,v6_rcx,v6_r8,v6_r11,v6_r9,v6_rax,v6_r10⟩ := runAdd ha he read5 hi h5 v5_rdi v5_rsi v5_rdx v5_rcx v5_r8 v5_r11 v5_r9 v5_rax
    rw [ite_eq_left bad] at h6 ⊢
    simp only [eventsLog,eventsData,List.flatMap_cons,List.flatMap_append]
    obtain ⟨s7,h7,p7,b7,v7_rax⟩ := runInvalid ha he h6 v6_rcx
    rw [b6] at b7
    obtain ⟨stored,remq,fr⟩ := Lantern.Proofs.ProcessPendingConsolidations.finish he read5.stored (read5.remaining he) read5.frame b7
    exact ⟨s7,h7,p1.join (p2.join (p3.join (p4.join (p5.join (p6.join (p7)))))),fr,stored,remq,⟨b7.value ▸ GetEligibleValidatorIndices.u64At_lt _ _,b7.value⟩,v7_rax⟩

end Lantern.Proofs.X86_64.ProcessPendingConsolidations

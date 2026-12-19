import LanternProofs.InactivitySchedule
import LanternProofs.InactivityFold
import LanternProofs.X86_64.ProcessInactivityUpdates.Logs

namespace Lantern.Proofs.X86_64.ProcessInactivityUpdates

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.ProcessInactivityUpdates
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.ProcessInactivityUpdates
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
open EthLib.Consensus (hasFlag)

variable {path : Tape}

theorem inspect (ha : admitted e m a) (he : Entry m a)
    (read : Progress m a s.mem.read idx) (hi : idx < a.validators)
    (h : Ready e a s 129)
    (grdi : s.regs.get .rdi = addr (source a idx))
    (grsi : s.regs.get .rsi = addr (biasPtr a))
    (grdx : s.regs.get .rdx = addr (recovery a))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr8 : s.regs.get .r8 = addr (current a))
    (gr9 : s.regs.get .r9 = addr (atFlag a idx))
    (gr10 : s.regs.get .r10 = addr (dest a idx))
    (gr11 : s.regs.get .r11 = addr (a.validators - idx)) :
    ∃ t, Ready e a t (if eligible a idx then (if hit a idx then 168 else 200) else 235) ∧
      Segment e s t (eventsLog e a (check a idx)) (eventsData e a (check a idx)) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (source a idx) ∧
      t.regs.get .rsi = addr (biasPtr a) ∧
      t.regs.get .rdx = addr (recovery a) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .r8 = addr (current a) ∧
      t.regs.get .r9 = addr (atFlag a idx) ∧
      t.regs.get .r10 = addr (dest a idx) ∧
      t.regs.get .r11 = addr (a.validators - idx) := by
  obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rsi,v1_rdx,v1_rcx,v1_r8,v1_r9,v1_r10,v1_r11⟩ := runActivation ha he read hi h grdi grsi grdx grcx gr8 gr9 gr10 gr11
  by_cases c1 : current a ≤ activation a idx
  · rw [ite_eq_left c1] at h1
    have read1 : Progress m a s1.mem.read idx := by rw [b1];exact read
    obtain ⟨s2,h2,p2,b2,v2_rdi,v2_rsi,v2_rdx,v2_rcx,v2_r8,v2_r9,v2_r10,v2_r11⟩ := runInactive ha he read1 hi h1 v1_rdi v1_rsi v1_rdx v1_rcx v1_r8 v1_r9 v1_r10 v1_r11
    by_cases c2 : slashed a idx = false
    · rw [ite_eq_left c2] at h2
      simp [check,retired,eligible,hit,active,c1,Nat.not_lt.mpr c1,c2]
      exact ⟨s2,h2,p1.join (p2),by rw [b2,b1],v2_rdi,v2_rsi,v2_rdx,v2_rcx,v2_r8,v2_r9,v2_r10,v2_r11⟩
    rw [ite_eq_right c2] at h2
    have read2 : Progress m a s2.mem.read idx := by rw [b2,b1];exact read
    obtain ⟨s3,h3,p3,b3,v3_rdi,v3_rsi,v3_rdx,v3_rcx,v3_r8,v3_r9,v3_r10,v3_r11⟩ := runWithdraw ha he read2 hi h2 v2_rdi v2_rsi v2_rdx v2_rcx v2_r8 v2_r9 v2_r10 v2_r11
    by_cases c3 : withdraw a idx ≤ current a
    · rw [ite_eq_left c3] at h3
      simp [check,retired,eligible,hit,active,c1,Nat.not_lt.mpr c1,show slashed a idx = true by simpa using c2,Nat.not_lt.mpr c3]
      exact ⟨s3,h3,p1.join (p2.join (p3)),by rw [b3,b2,b1],v3_rdi,v3_rsi,v3_rdx,v3_rcx,v3_r8,v3_r9,v3_r10,v3_r11⟩
    rw [ite_eq_right c3] at h3
    simp [check,retired,eligible,hit,active,c1,Nat.not_lt.mpr c1,show slashed a idx = true by simpa using c2,Nat.lt_of_not_ge c3]
    exact ⟨s3,h3,p1.join (p2.join (p3)),by rw [b3,b2,b1],v3_rdi,v3_rsi,v3_rdx,v3_rcx,v3_r8,v3_r9,v3_r10,v3_r11⟩
  rw [ite_eq_right c1] at h1
  have read1 : Progress m a s1.mem.read idx := by rw [b1];exact read
  obtain ⟨s2,h2,p2,b2,v2_rdi,v2_rsi,v2_rdx,v2_rcx,v2_r8,v2_r9,v2_r10,v2_r11⟩ := runExitCheck ha he read1 hi h1 v1_rdi v1_rsi v1_rdx v1_rcx v1_r8 v1_r9 v1_r10 v1_r11
  by_cases c2 : exitAt a idx < current a
  · rw [ite_eq_left c2] at h2
    have read2 : Progress m a s2.mem.read idx := by rw [b2,b1];exact read
    obtain ⟨s3,h3,p3,b3,v3_rdi,v3_rsi,v3_rdx,v3_rcx,v3_r8,v3_r9,v3_r10,v3_r11⟩ := runInactive ha he read2 hi h2 v2_rdi v2_rsi v2_rdx v2_rcx v2_r8 v2_r9 v2_r10 v2_r11
    by_cases c3 : slashed a idx = false
    · rw [ite_eq_left c3] at h3
      simp [check,retired,eligible,hit,active,c1,c2,Nat.not_le.mpr c2,c3]
      exact ⟨s3,h3,p1.join (p2.join (p3)),by rw [b3,b2,b1],v3_rdi,v3_rsi,v3_rdx,v3_rcx,v3_r8,v3_r9,v3_r10,v3_r11⟩
    rw [ite_eq_right c3] at h3
    have read3 : Progress m a s3.mem.read idx := by rw [b3,b2,b1];exact read
    obtain ⟨s4,h4,p4,b4,v4_rdi,v4_rsi,v4_rdx,v4_rcx,v4_r8,v4_r9,v4_r10,v4_r11⟩ := runWithdraw ha he read3 hi h3 v3_rdi v3_rsi v3_rdx v3_rcx v3_r8 v3_r9 v3_r10 v3_r11
    by_cases c4 : withdraw a idx ≤ current a
    · rw [ite_eq_left c4] at h4
      simp [check,retired,eligible,hit,active,c1,c2,Nat.not_le.mpr c2,show slashed a idx = true by simpa using c3,Nat.not_lt.mpr c4]
      exact ⟨s4,h4,p1.join (p2.join (p3.join (p4))),by rw [b4,b3,b2,b1],v4_rdi,v4_rsi,v4_rdx,v4_rcx,v4_r8,v4_r9,v4_r10,v4_r11⟩
    rw [ite_eq_right c4] at h4
    simp [check,retired,eligible,hit,active,c1,c2,Nat.not_le.mpr c2,show slashed a idx = true by simpa using c3,Nat.lt_of_not_ge c4]
    exact ⟨s4,h4,p1.join (p2.join (p3.join (p4))),by rw [b4,b3,b2,b1],v4_rdi,v4_rsi,v4_rdx,v4_rcx,v4_r8,v4_r9,v4_r10,v4_r11⟩
  rw [ite_eq_right c2] at h2
  have read2 : Progress m a s2.mem.read idx := by rw [b2,b1];exact read
  obtain ⟨s3,h3,p3,b3,v3_rdi,v3_rsi,v3_rdx,v3_rcx,v3_r8,v3_r9,v3_r10,v3_r11⟩ := runSlashed ha he read2 hi h2 v2_rdi v2_rsi v2_rdx v2_rcx v2_r8 v2_r9 v2_r10 v2_r11
  by_cases c3 : slashed a idx = true
  · rw [ite_eq_left c3] at h3
    simp [check,retired,eligible,hit,active,c1,c2,Nat.lt_of_not_ge c1,Nat.le_of_not_lt c2,c3]
    exact ⟨s3,h3,p1.join (p2.join (p3)),by rw [b3,b2,b1],v3_rdi,v3_rsi,v3_rdx,v3_rcx,v3_r8,v3_r9,v3_r10,v3_r11⟩
  rw [ite_eq_right c3] at h3
  have read3 : Progress m a s3.mem.read idx := by rw [b3,b2,b1];exact read
  obtain ⟨s4,h4,p4,b4,v4_rdi,v4_rsi,v4_rdx,v4_rcx,v4_r8,v4_r9,v4_r10,v4_r11⟩ := runFlag ha he read3 hi h3 v3_rdi v3_rsi v3_rdx v3_rcx v3_r8 v3_r9 v3_r10 v3_r11
  by_cases c4 : hasFlag (a.flags idx) 1 = false
  · rw [ite_eq_left c4] at h4
    simp [check,retired,eligible,hit,active,c1,c2,Nat.lt_of_not_ge c1,Nat.le_of_not_lt c2,show slashed a idx = false by simpa using c3,c4]
    exact ⟨s4,h4,p1.join (p2.join (p3.join (p4))),by rw [b4,b3,b2,b1],v4_rdi,v4_rsi,v4_rdx,v4_rcx,v4_r8,v4_r9,v4_r10,v4_r11⟩
  rw [ite_eq_right c4] at h4
  simp [check,retired,eligible,hit,active,c1,c2,Nat.lt_of_not_ge c1,Nat.le_of_not_lt c2,show slashed a idx = false by simpa using c3,show hasFlag (a.flags idx) 1 = true by simpa using c4]
  exact ⟨s4,h4,p1.join (p2.join (p3.join (p4))),by rw [b4,b3,b2,b1],v4_rdi,v4_rsi,v4_rdx,v4_rcx,v4_r8,v4_r9,v4_r10,v4_r11⟩

end Lantern.Proofs.X86_64.ProcessInactivityUpdates

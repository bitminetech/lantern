import LanternProofs.ParticipationMatching
import LanternProofs.GetUnslashedParticipatingIndices
import LanternProofs.X86_64.GetUnslashedParticipatingIndices.Inspect

namespace Lantern.Proofs.X86_64.GetUnslashedParticipatingIndices

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetUnslashedParticipatingIndices
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.GetUnslashedParticipatingIndices
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {j : Nat}


variable {path : Tape}

theorem traverseAll (ha : admitted e m a) (he : Entry m a) (room : extent a ≤ a.room)
    (read : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s.mem.read) (fuel : idx+n = a.validators) (le : j ≤ idx)
    (h : Ready e a s 126)
    (grdi : s.regs.get .rdi = addr (source a idx))
    (grsi : s.regs.get .rsi = addr (atFlag a idx))
    (grdx : s.regs.get .rdx = addr (a.epoch))
    (grcx : s.regs.get .rcx = addr (a.bit))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (a.validators))
    (gr10 : s.regs.get .r10 = addr (idx))
    (gr11 : s.regs.get .r11 = addr (j)) :
    ∃ t, Ready e a t 212 ∧
      Segment e s t (eventsLog e a (scan m a n idx j)) (eventsData e a (scan m a n idx j)) ∧
      Filled a s.mem.read t.mem.read j (indices m a idx n) ∧
      t.regs.get .rax = addr (0) := by
  have bound := he.validatorsLt
  induction n generalizing idx j s with
  | zero =>
    obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rsi,v1_rdx,v1_rcx,v1_r8,v1_r9,v1_r10,v1_r11⟩ := runTest ha he (by omega) h grdi grsi grdx grcx gr8 gr9 gr10 gr11
    rw [ite_eq_left (by omega)] at h1
    obtain ⟨s2,h2,p2,b2⟩ := runFinish ha he room (by omega) h1 v1_r8 v1_r11
    obtain ⟨s3,h3,p3,b3,v3_rax⟩ := runDone ha h2
    rw [b1,← b3] at b2
    have empty : indices m a idx 0 = [] := by simp [indices]
    rw [empty,scan]
    exact ⟨s3,h3,p1.join (p2.join (p3)),Filled.endList b2,v3_rax⟩
  | succ n ih =>
    obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rsi,v1_rdx,v1_rcx,v1_r8,v1_r9,v1_r10,v1_r11⟩ := runTest ha he (by omega) h grdi grsi grdx grcx gr8 gr9 gr10 gr11
    have hi : idx < a.validators := by omega
    have hj : j < a.validators := by omega
    rw [ite_eq_right (by omega)] at h1
    have read1 : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s1.mem.read := by rw [b1];exact read
    obtain ⟨s2,h2,p2,b2,v2_rdi,v2_rsi,v2_rdx,v2_rcx,v2_r8,v2_r9,v2_r10,v2_r11⟩ := inspect ha he read1 hi h1 v1_rdi v1_rsi v1_rdx v1_rcx v1_r8 v1_r9 v1_r10 v1_r11
    have read2 : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s2.mem.read := by rw [b2,b1];exact read
    rw [scan,indicesStep]
    by_cases yes : picked m a idx = true
    · rw [ite_eq_left yes] at h2
      simp only [yes,↓reduceIte,Bool.false_eq_true]
      obtain ⟨s3,h3,p3,b3,v3_rdi,v3_rsi,v3_rdx,v3_rcx,v3_r8,v3_r9,v3_r10,v3_r11⟩ := runEmit ha he hi room hj h2 v2_rdi v2_rsi v2_rdx v2_rcx v2_r8 v2_r9 v2_r10 v2_r11
      obtain ⟨s4,h4,p4,b4,v4_rdi,v4_rsi,v4_rdx,v4_rcx,v4_r8,v4_r9,v4_r10,v4_r11⟩ := runBump ha he h3 v3_rdi v3_rsi v3_rdx v3_rcx v3_r8 v3_r9 v3_r10 v3_r11
      obtain ⟨s5,h5,p5,b5,v5_rdi,v5_rsi,v5_rdx,v5_rcx,v5_r8,v5_r9,v5_r10,v5_r11⟩ := runNext ha he h4 v4_rdi v4_rsi v4_rdx v4_rcx v4_r8 v4_r9 v4_r10 v4_r11
      have read5 : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s5.mem.read := by rw [b5,b4];exact read2.step (destSpan he room hj) b3
      obtain ⟨s6,h6,p6,b6,v6_rax⟩ := ih (idx:=idx+1) (j:=j+1) read5 (by omega) (by omega) h5 v5_rdi v5_rsi v5_rdx v5_rcx v5_r8 v5_r9 v5_r10 v5_r11
      rw [b5,b4] at b6
      rw [b2,b1] at b3
      rw [show eventsLog e a (.test :: _) = testLog e a ++ eventsLog e a _ from rfl,appLog]
      rw [show eventsData e a (.test :: _) = testData e a ++ eventsData e a _ from rfl,appData]
      exact ⟨s6,h6,p1.join (p2.join (p3.join (p4.join (p5.join (p6))))),Filled.cons he room hj hi b3 b6,v6_rax⟩
    · rw [ite_eq_right yes] at h2
      simp only [yes,↓reduceIte,Bool.false_eq_true]
      obtain ⟨s3,h3,p3,b3,v3_rdi,v3_rsi,v3_rdx,v3_rcx,v3_r8,v3_r9,v3_r10,v3_r11⟩ := runNext ha he h2 v2_rdi v2_rsi v2_rdx v2_rcx v2_r8 v2_r9 v2_r10 v2_r11
      have read3 : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s3.mem.read := by rw [b3,b2,b1];exact read
      obtain ⟨s6,h6,p6,b6,v6_rax⟩ := ih (idx:=idx+1) (j:=j) read3 (by omega) (by omega) h3 v3_rdi v3_rsi v3_rdx v3_rcx v3_r8 v3_r9 v3_r10 v3_r11
      rw [b3,b2,b1] at b6
      rw [show eventsLog e a (.test :: _) = testLog e a ++ eventsLog e a _ from rfl,appLog]
      rw [show eventsData e a (.test :: _) = testData e a ++ eventsData e a _ from rfl,appData]
      exact ⟨s6,h6,p1.join (p2.join (p3.join (p6))),b6,v6_rax⟩

end Lantern.Proofs.X86_64.GetUnslashedParticipatingIndices

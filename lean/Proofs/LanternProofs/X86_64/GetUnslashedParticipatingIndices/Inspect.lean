import LanternProofs.ParticipationMatching
import LanternProofs.GetUnslashedParticipatingIndices
import LanternProofs.X86_64.GetUnslashedParticipatingIndices.Logs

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

theorem inspect (ha : admitted e m a) (he : Entry m a)
    (read : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s.mem.read) (hi : idx < a.validators)
    (h : Ready e a s 131)
    (grdi : s.regs.get .rdi = addr (source a idx))
    (grsi : s.regs.get .rsi = addr (atFlag a idx))
    (grdx : s.regs.get .rdx = addr (a.epoch))
    (grcx : s.regs.get .rcx = addr (a.bit))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (a.validators))
    (gr10 : s.regs.get .r10 = addr (idx))
    (gr11 : s.regs.get .r11 = addr (j)) :
    ∃ t, Ready e a t (if picked m a idx then 171 else 189) ∧
      Segment e s t (eventsLog e a (check m a idx)) (eventsData e a (check m a idx)) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (source a idx) ∧
      t.regs.get .rsi = addr (atFlag a idx) ∧
      t.regs.get .rdx = addr (a.epoch) ∧
      t.regs.get .rcx = addr (a.bit) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (a.validators) ∧
      t.regs.get .r10 = addr (idx) ∧
      t.regs.get .r11 = addr (j) := by
  unfold check
  obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rsi,v1_rdx,v1_rcx,v1_r8,v1_r9,v1_r10,v1_r11⟩ := runActivation ha he read hi h grdi grsi grdx grcx gr8 gr9 gr10 gr11
  by_cases c1 : a.epoch < activation m a idx
  · rw [ite_eq_left c1] at h1 ⊢
    have take : picked m a idx = false := by simp [picked,active,Nat.not_le.mpr c1]
    simp only [take,Bool.false_eq_true,↓reduceIte]
    exact ⟨s1,h1,p1,by rw [b1],v1_rdi,v1_rsi,v1_rdx,v1_rcx,v1_r8,v1_r9,v1_r10,v1_r11⟩
  rw [ite_eq_right c1] at h1 ⊢
  have read1 : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s1.mem.read := by rw [b1];exact read
  obtain ⟨s2,h2,p2,b2,v2_rdi,v2_rsi,v2_rdx,v2_rcx,v2_r8,v2_r9,v2_r10,v2_r11⟩ := runExitCheck ha he read1 hi h1 v1_rdi v1_rsi v1_rdx v1_rcx v1_r8 v1_r9 v1_r10 v1_r11
  by_cases c2 : exitAt m a idx ≤ a.epoch
  · rw [ite_eq_left c2] at h2 ⊢
    have take : picked m a idx = false := by simp [picked,active,Nat.not_lt.mpr c2]
    simp only [take,Bool.false_eq_true,↓reduceIte]
    exact ⟨s2,h2,p1.join (p2),by rw [b2,b1],v2_rdi,v2_rsi,v2_rdx,v2_rcx,v2_r8,v2_r9,v2_r10,v2_r11⟩
  rw [ite_eq_right c2] at h2 ⊢
  have read2 : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s2.mem.read := by rw [b2,b1];exact read
  obtain ⟨s3,h3,p3,b3,v3_rdi,v3_rsi,v3_rdx,v3_rcx,v3_r8,v3_r9,v3_r10,v3_r11⟩ := runSlashed ha he read2 hi h2 v2_rdi v2_rsi v2_rdx v2_rcx v2_r8 v2_r9 v2_r10 v2_r11
  by_cases c3 : slashed m a idx ≠ 0
  · rw [ite_eq_left c3] at h3 ⊢
    have take : picked m a idx = false := by simp [picked,eligible,c3]
    simp only [take,Bool.false_eq_true,↓reduceIte]
    exact ⟨s3,h3,p1.join (p2.join (p3)),by rw [b3,b2,b1],v3_rdi,v3_rsi,v3_rdx,v3_rcx,v3_r8,v3_r9,v3_r10,v3_r11⟩
  rw [ite_eq_right c3] at h3 ⊢
  have read3 : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s3.mem.read := by rw [b3,b2,b1];exact read
  obtain ⟨s4,h4,p4,b4,v4_rdi,v4_rsi,v4_rdx,v4_rcx,v4_r8,v4_r9,v4_r10,v4_r11⟩ := runFlag ha he read3 hi h3 v3_rdi v3_rsi v3_rdx v3_rcx v3_r8 v3_r9 v3_r10 v3_r11
  by_cases c4 : ¬ ((flags m a idx >>> a.bit) &&& 1) = 1
  · rw [ite_eq_left c4] at h4
    have take : picked m a idx = false := by simp only [picked,active,eligible,Nat.le_of_not_lt c1,Nat.lt_of_not_ge c2,Classical.byContradiction c3,c4,decide_true,decide_false,Bool.and_true,Bool.and_false]
    simp only [take,Bool.false_eq_true,↓reduceIte]
    exact ⟨s4,h4,p1.join (p2.join (p3.join (p4))),by rw [b4,b3,b2,b1],v4_rdi,v4_rsi,v4_rdx,v4_rcx,v4_r8,v4_r9,v4_r10,v4_r11⟩
  rw [ite_eq_right c4] at h4
  have take : picked m a idx = true := by simp only [picked,active,eligible,Nat.le_of_not_lt c1,Nat.lt_of_not_ge c2,Classical.byContradiction c3,Classical.byContradiction c4,decide_true,decide_false,Bool.and_true,Bool.and_false]
  simp only [take,Bool.false_eq_true,↓reduceIte]
  exact ⟨s4,h4,p1.join (p2.join (p3.join (p4))),by rw [b4,b3,b2,b1],v4_rdi,v4_rsi,v4_rdx,v4_rcx,v4_r8,v4_r9,v4_r10,v4_r11⟩

end Lantern.Proofs.X86_64.GetUnslashedParticipatingIndices

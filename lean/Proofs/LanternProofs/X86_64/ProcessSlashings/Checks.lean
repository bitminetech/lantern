import LanternProofs.SlashingPenaltySchedule
import LanternProofs.X86_64.ProcessSlashings.Logs

namespace Lantern.Proofs.X86_64.ProcessSlashings

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.ProcessSlashings
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.ProcessSlashings
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {acc : Nat} {xs : Array UInt64}

variable {path : Tape}

theorem checkDue (ha : admitted e m a) (he : Entry m a)
    (read : Progress m a s.mem.read xs) (hi : idx < a.validators)
    (h : Ready e a s 311)
    (grcx : s.regs.get .rcx = addr (a.out))
    (grsi : s.regs.get .rsi = addr (record a idx))
    (gr8 : s.regs.get .r8 = addr (a.validators - idx))
    (grdi : s.regs.get .rdi = addr (due a))
    (gr9 : s.regs.get .r9 = addr (cell a idx))
    (gr10 : s.regs.get .r10 = addr (rate a))
    (gr11 : s.regs.get .r11 = addr (divisor a)) :
    ∃ t, Ready e a t (if selected a idx then 335 else 409) ∧
      Segment e s t (eventsLog e a (checks a idx)) (eventsData e a (checks a idx)) ∧
      Progress m a t.mem.read xs ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .rsi = addr (record a idx) ∧
      t.regs.get .r8 = addr (a.validators - idx) ∧
      t.regs.get .rdi = addr (due a) ∧
      t.regs.get .r9 = addr (cell a idx) ∧
      t.regs.get .r10 = addr (rate a) ∧
      t.regs.get .r11 = addr (divisor a) := by
  obtain ⟨s1,h1,p1,b1,v1_rcx,v1_rsi,v1_r8,v1_rdi,v1_r9,v1_r10,v1_r11⟩ := runFlag ha he (read.read he hi (off:=88) (by decide) (by decide)) hi h grcx grsi gr8 grdi gr9 gr10 gr11
  unfold checks
  by_cases c1 : slashed a idx = false
  · rw [ite_eq_left c1] at h1
    rw [ite_eq_left c1]
    rw [show selected a idx = false by simp [selected,c1]]
    have read1 : Progress m a s1.mem.read xs := by rw [b1];exact read
    exact ⟨s1,h1,p1,read1,v1_rcx,v1_rsi,v1_r8,v1_rdi,v1_r9,v1_r10,v1_r11⟩
  rw [ite_eq_right c1] at h1
  rw [ite_eq_right c1]
  have read1 : Progress m a s1.mem.read xs := by rw [b1];exact read
  obtain ⟨s2,h2,p2,b2,v2_rcx,v2_rsi,v2_r8,v2_rdi,v2_r9,v2_r10,v2_r11⟩ := runDue ha he ((read1.read he hi (off:=120) (by decide) (by decide)).trans (withdrawRead he idx hi)) hi h1 v1_rcx v1_rsi v1_r8 v1_rdi v1_r9 v1_r10 v1_r11
  by_cases c2 : withdraw a idx ≠ due a
  · rw [ite_eq_left c2] at h2
    rw [show selected a idx = false by simp [selected,c1,c2]]
    have read2 : Progress m a s2.mem.read xs := by rw [b2,b1];exact read
    exact ⟨s2,h2,p1.join (p2),read2,v2_rcx,v2_rsi,v2_r8,v2_rdi,v2_r9,v2_r10,v2_r11⟩
  rw [ite_eq_right c2] at h2
  rw [show selected a idx = true by simp [selected,c1,show withdraw a idx = due a by omega]]
  have read2 : Progress m a s2.mem.read xs := by rw [b2,b1];exact read
  exact ⟨s2,h2,p1.join (p2),read2,v2_rcx,v2_rsi,v2_r8,v2_rdi,v2_r9,v2_r10,v2_r11⟩

end Lantern.Proofs.X86_64.ProcessSlashings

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

theorem applyDebit (ha : admitted e m a) (he : Entry m a)
    (read : Progress m a s.mem.read xs) (hi : idx < a.validators) (good : valid a idx)
    (h : Ready e a s 392)
    (grcx : s.regs.get .rcx = addr (a.out))
    (grsi : s.regs.get .rsi = addr (record a idx))
    (gr8 : s.regs.get .r8 = addr (a.validators - idx))
    (grdi : s.regs.get .rdi = addr (due a))
    (gr9 : s.regs.get .r9 = addr (cell a idx))
    (gr10 : s.regs.get .r10 = addr (rate a))
    (gr11 : s.regs.get .r11 = addr (divisor a))
    (grax : s.regs.get .rax = addr (penalty a idx)) :
    ∃ t, Ready e a t 409 ∧
      Segment e s t (eventsLog e a (charge a idx xs)) (eventsData e a (charge a idx xs)) ∧
      Progress m a t.mem.read (debit a idx xs) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .rsi = addr (record a idx) ∧
      t.regs.get .r8 = addr (a.validators - idx) ∧
      t.regs.get .rdi = addr (due a) ∧
      t.regs.get .r9 = addr (cell a idx) ∧
      t.regs.get .r10 = addr (rate a) ∧
      t.regs.get .r11 = addr (divisor a) := by
  obtain ⟨s1,h1,p1,b1,v1_rcx,v1_rsi,v1_r8,v1_rdi,v1_r9,v1_r10,v1_r11,v1_rax,v1_rdx⟩ := runBalance ha he (read.stored.2 idx hi) hi good h grcx grsi gr8 grdi gr9 gr10 gr11 grax
  unfold charge
  by_cases c1 : penalty a idx ≤ bal xs idx
  · rw [ite_eq_left c1] at h1
    rw [ite_eq_left c1]
    have eq : min (bal xs idx) (penalty a idx) = penalty a idx := Nat.min_eq_right c1
    obtain ⟨s2,h2,p2,b2,v2_rcx,v2_rsi,v2_r8,v2_rdi,v2_r9,v2_r10,v2_r11⟩ := runWrite ha he hi h1 v1_rcx v1_rsi v1_r8 v1_rdi v1_r9 v1_r10 v1_r11 v1_rdx (by rw [eq];exact v1_rax)
    rw [b1] at b2
    exact ⟨s2,h2,p1.join (p2),read.put he hi b2,v2_rcx,v2_rsi,v2_r8,v2_rdi,v2_r9,v2_r10,v2_r11⟩
  rw [ite_eq_right c1] at h1
  rw [ite_eq_right c1]
  obtain ⟨s2,h2,p2,b2,v2_rcx,v2_rsi,v2_r8,v2_rdi,v2_r9,v2_r10,v2_r11,v2_rdx,v2_rax⟩ := runClip ha he h1 v1_rcx v1_rsi v1_r8 v1_rdi v1_r9 v1_r10 v1_r11 v1_rdx
  have eq : min (bal xs idx) (penalty a idx) = bal xs idx := Nat.min_eq_left (by omega)
  obtain ⟨s3,h3,p3,b3,v3_rcx,v3_rsi,v3_r8,v3_rdi,v3_r9,v3_r10,v3_r11⟩ := runWrite ha he hi h2 v2_rcx v2_rsi v2_r8 v2_rdi v2_r9 v2_r10 v2_r11 v2_rdx (by rw [eq];exact v2_rax)
  rw [b2,b1] at b3
  exact ⟨s3,h3,p1.join (p2.join (p3)),read.put he hi b3,v3_rcx,v3_rsi,v3_r8,v3_rdi,v3_r9,v3_r10,v3_r11⟩

end Lantern.Proofs.X86_64.ProcessSlashings

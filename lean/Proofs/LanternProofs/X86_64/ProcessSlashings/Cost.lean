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

theorem calculate (ha : admitted e m a) (he : Entry m a)
    (read : Progress m a s.mem.read xs) (hi : idx < a.validators) (ok : safe a)
    (h : Ready e a s 335)
    (grcx : s.regs.get .rcx = addr (a.out))
    (grsi : s.regs.get .rsi = addr (record a idx))
    (gr8 : s.regs.get .r8 = addr (a.validators - idx))
    (grdi : s.regs.get .rdi = addr (due a))
    (gr9 : s.regs.get .r9 = addr (cell a idx))
    (gr10 : s.regs.get .r10 = addr (rate a))
    (gr11 : s.regs.get .r11 = addr (divisor a)) :
    ∃ t, Ready e a t (if valid a idx then 392 else 432) ∧
      Segment e s t (eventsLog e a (cost a idx)) (eventsData e a (cost a idx)) ∧
      Progress m a t.mem.read xs ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .rsi = addr (record a idx) ∧
      t.regs.get .r8 = addr (a.validators - idx) ∧
      t.regs.get .rdi = addr (due a) ∧
      t.regs.get .r9 = addr (cell a idx) ∧
      t.regs.get .r10 = addr (rate a) ∧
      t.regs.get .r11 = addr (divisor a) ∧
      (valid a idx → t.regs.get .rax = addr (penalty a idx)) := by
  obtain ⟨s1,h1,p1,b1,v1_rcx,v1_rsi,v1_r8,v1_rdi,v1_r9,v1_r10,v1_r11,v1_rax,v1_rdx⟩ := runProduct ha he ((read.read he hi (off:=80) (by decide) (by decide)).trans (effectiveRead he idx hi)) hi ok h grcx grsi gr8 grdi gr9 gr10 gr11
  unfold cost
  by_cases c1 : 2^64 ≤ product a idx
  · rw [ite_eq_left c1] at h1
    rw [ite_eq_left c1]
    have bad : ¬valid a idx := by unfold valid;omega
    rw [ite_eq_right bad]
    have read1 : Progress m a s1.mem.read xs := by rw [b1];exact read
    exact ⟨s1,h1,p1,read1,v1_rcx,v1_rsi,v1_r8,v1_rdi,v1_r9,v1_r10,v1_r11,fun h => False.elim (bad h)⟩
  rw [ite_eq_right c1] at h1
  rw [ite_eq_right c1]
  have fit : product a idx < 2^64 := by omega
  obtain ⟨s2,h2,p2,b2,v2_rcx,v2_rsi,v2_r8,v2_rdi,v2_r9,v2_r10,v2_r11,v2_rax,v2_rdx⟩ := runForked ha he ok h1 v1_rcx v1_rsi v1_r8 v1_rdi v1_r9 v1_r10 v1_r11 v1_rax v1_rdx
  by_cases c2 : modern a.fork = true
  · rw [ite_eq_left c2] at h2
    rw [ite_eq_left c2]
    have eq : penalty a idx = product a idx := ite_eq_left c2
    have good : valid a idx := ⟨fit,by rw [eq];exact fit⟩
    rw [ite_eq_left good]
    have read2 : Progress m a s2.mem.read xs := by rw [b2,b1];exact read
    rw [← eq] at v2_rax
    exact ⟨s2,h2,p1.join (p2),read2,v2_rcx,v2_rsi,v2_r8,v2_rdi,v2_r9,v2_r10,v2_r11,fun _ => v2_rax⟩
  rw [ite_eq_right c2] at h2
  rw [ite_eq_right c2]
  obtain ⟨s3,h3,p3,b3,v3_rcx,v3_rsi,v3_r8,v3_rdi,v3_r9,v3_r10,v3_r11,v3_rax⟩ := runOlder ha he ok fit c2 h2 v2_rcx v2_rsi v2_r8 v2_rdi v2_r9 v2_r10 v2_r11 v2_rax v2_rdx
  by_cases c3 : 2^64 ≤ penalty a idx
  · rw [ite_eq_left c3] at h3
    rw [ite_eq_left c3]
    have bad : ¬valid a idx := by unfold valid;omega
    rw [ite_eq_right bad]
    have read3 : Progress m a s3.mem.read xs := by rw [b3,b2,b1];exact read
    exact ⟨s3,h3,p1.join (p2.join (p3)),read3,v3_rcx,v3_rsi,v3_r8,v3_rdi,v3_r9,v3_r10,v3_r11,fun h => False.elim (bad h)⟩
  rw [ite_eq_right c3] at h3
  rw [ite_eq_right c3]
  have good : valid a idx := ⟨fit,by omega⟩
  rw [ite_eq_left good]
  have read3 : Progress m a s3.mem.read xs := by rw [b3,b2,b1];exact read
  exact ⟨s3,h3,p1.join (p2.join (p3)),read3,v3_rcx,v3_rsi,v3_r8,v3_rdi,v3_r9,v3_r10,v3_r11,fun _ => v3_rax⟩

end Lantern.Proofs.X86_64.ProcessSlashings

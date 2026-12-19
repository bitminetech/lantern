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

theorem adjust (ha : admitted e m a) (he : Entry m a)
    (read : Progress m a s.mem.read idx) (hi : idx < a.validators) (el : eligible a idx = true)
    (h : Ready e a s (if hit a idx then 168 else 200))
    (grdi : s.regs.get .rdi = addr (source a idx))
    (grsi : s.regs.get .rsi = addr (biasPtr a))
    (grdx : s.regs.get .rdx = addr (recovery a))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr8 : s.regs.get .r8 = addr (current a))
    (gr9 : s.regs.get .r9 = addr (atFlag a idx))
    (gr10 : s.regs.get .r10 = addr (dest a idx))
    (gr11 : s.regs.get .r11 = addr (a.validators - idx)) :
    ∃ t, Ready e a t (if bad a idx then 275 else 220) ∧
      Segment e s t (eventsLog e a (changeScore a idx)) (eventsData e a (changeScore a idx)) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (source a idx) ∧
      t.regs.get .rsi = addr (biasPtr a) ∧
      t.regs.get .rdx = addr (recovery a) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .r8 = addr (current a) ∧
      t.regs.get .r9 = addr (atFlag a idx) ∧
      t.regs.get .r10 = addr (dest a idx) ∧
      t.regs.get .r11 = addr (a.validators - idx) ∧
      (¬bad a idx → t.regs.get .rax = addr (scored a idx)) := by
  by_cases yes : hit a idx = true
  · rw [ite_eq_left yes] at h
    unfold changeScore
    rw [ite_eq_left yes]
    obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rsi,v1_rdx,v1_rcx,v1_r8,v1_r9,v1_r10,v1_r11,v1_rax⟩ := runHit ha he read hi h grdi grsi grdx grcx gr8 gr9 gr10 gr11
    have dec : scored a idx = (a.scores idx).toNat-1 := by rw [scored,ite_eq_left yes]
    have test : bad a idx ↔ biasPtr a = 0 := by
      rw [bad,ptrFail,dec]
      have := (a.scores idx).toNat_lt
      exact ⟨fun h => h.2.resolve_right (by omega),fun h => ⟨el,.inl h⟩⟩
    by_cases c1 : (a.scores idx).toNat = 0
    · rw [ite_eq_left c1] at h1
      rw [ite_eq_left c1]
      obtain ⟨s2,h2,p2,b2,v2_rdi,v2_rsi,v2_rdx,v2_rcx,v2_r8,v2_r9,v2_r10,v2_r11,v2_rax⟩ := runCheckHit ha he h1 v1_rdi v1_rsi v1_rdx v1_rcx v1_r8 v1_r9 v1_r10 v1_r11 v1_rax
      have ht : Ready e a s2 (if bad a idx then 275 else 220) := by simp only [test];exact h2
      exact ⟨s2,ht,p1.join (p2),by rw [b2,b1],v2_rdi,v2_rsi,v2_rdx,v2_rcx,v2_r8,v2_r9,v2_r10,v2_r11,by intro _;rw [dec,v2_rax,c1]⟩
    rw [ite_eq_right c1] at h1
    rw [ite_eq_right c1]
    obtain ⟨s2,h2,p2,b2,v2_rdi,v2_rsi,v2_rdx,v2_rcx,v2_r8,v2_r9,v2_r10,v2_r11,v2_rax⟩ := runDec ha he c1 h1 v1_rdi v1_rsi v1_rdx v1_rcx v1_r8 v1_r9 v1_r10 v1_r11 v1_rax
    obtain ⟨s3,h3,p3,b3,v3_rdi,v3_rsi,v3_rdx,v3_rcx,v3_r8,v3_r9,v3_r10,v3_r11,v3_rax⟩ := runCheckHit ha he h2 v2_rdi v2_rsi v2_rdx v2_rcx v2_r8 v2_r9 v2_r10 v2_r11 v2_rax
    have ht : Ready e a s3 (if bad a idx then 275 else 220) := by simp only [test];exact h3
    exact ⟨s3,ht,p1.join (p2.join (p3)),by rw [b3,b2,b1],v3_rdi,v3_rsi,v3_rdx,v3_rcx,v3_r8,v3_r9,v3_r10,v3_r11,by intro _;rw [dec,v3_rax]⟩
  rw [ite_eq_right yes] at h
  unfold changeScore
  rw [ite_eq_right yes]
  obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rsi,v1_rdx,v1_rcx,v1_r8,v1_r9,v1_r10,v1_r11⟩ := runMiss ha he h grdi grsi grdx grcx gr8 gr9 gr10 gr11
  have sum : scored a idx = (a.scores idx).toNat+a.bias.toNat := by rw [scored,ite_eq_right yes]
  by_cases c1 : biasPtr a = 0
  · rw [ite_eq_left c1] at h1
    have err : bad a idx := ⟨el,.inl (ptrFail.mp c1)⟩
    rw [ite_eq_left err,ite_eq_left c1]
    exact ⟨s1,h1,p1,by rw [b1],v1_rdi,v1_rsi,v1_rdx,v1_rcx,v1_r8,v1_r9,v1_r10,v1_r11,fun no => (no err).elim⟩
  rw [ite_eq_right c1] at h1
  rw [ite_eq_right c1,sum]
  have read1 : Progress m a s1.mem.read idx := by rw [b1];exact read
  obtain ⟨s2,h2,p2,b2,v2_rdi,v2_rsi,v2_rdx,v2_rcx,v2_r8,v2_r9,v2_r10,v2_r11,v2_rax⟩ := runAdd ha he read1 hi c1 h1 v1_rdi v1_rsi v1_rdx v1_rcx v1_r8 v1_r9 v1_r10 v1_r11
  by_cases c2 : 2^64 ≤ (a.scores idx).toNat+a.bias.toNat
  · rw [ite_eq_left c2] at h2
    have err : bad a idx := ⟨el,.inr (by rw [sum];exact c2)⟩
    rw [ite_eq_left err,ite_eq_left c2]
    exact ⟨s2,h2,p1.join (p2),by rw [b2,b1],v2_rdi,v2_rsi,v2_rdx,v2_rcx,v2_r8,v2_r9,v2_r10,v2_r11,fun no => (no err).elim⟩
  rw [ite_eq_right c2] at h2
  have ok : ¬bad a idx := by rw [bad,sum,← ptrFail];exact fun h => h.2.elim c1 c2
  rw [ite_eq_right ok,ite_eq_right c2]
  obtain ⟨s3,h3,p3,b3,v3_rdi,v3_rsi,v3_rdx,v3_rcx,v3_r8,v3_r9,v3_r10,v3_r11,v3_rax⟩ := runAdvance ha he h2 v2_rdi v2_rsi v2_rdx v2_rcx v2_r8 v2_r9 v2_r10 v2_r11 v2_rax
  exact ⟨s3,h3,p1.join (p2.join (p3)),by rw [b3,b2,b1],v3_rdi,v3_rsi,v3_rdx,v3_rcx,v3_r8,v3_r9,v3_r10,v3_r11,fun _ => v3_rax⟩

end Lantern.Proofs.X86_64.ProcessInactivityUpdates

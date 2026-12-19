import LanternProofs.InactivitySchedule
import LanternProofs.InactivityFold
import LanternProofs.X86_64.ProcessInactivityUpdates.Row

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

theorem traverseAll (ha : admitted e m a) (he : Entry m a) (en : need a ≤ a.capacity)
    (nz : current a ≠ 0) {last : EndAt} (scan : Scan a idx last path)
    (read : Progress m a s.mem.read idx) (prior : valid a idx)
    (h : Ready e a s 120)
    (grdi : s.regs.get .rdi = addr (source a idx))
    (grsi : s.regs.get .rsi = addr (biasPtr a))
    (grdx : s.regs.get .rdx = addr (recovery a))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr8 : s.regs.get .r8 = addr (current a))
    (gr9 : s.regs.get .r9 = addr (atFlag a idx))
    (gr10 : s.regs.get .r10 = addr (dest a idx))
    (gr11 : s.regs.get .r11 = addr (a.validators - idx)) :
    ∃ t, Ready e a t (returnAt last) ∧
      Segment e s t (eventsLog e a (path)) (eventsData e a (path)) ∧
      (∀ q, ¬Writable a q → t.mem.read q = m q) ∧
      Result m a (t.regs.get .rax).toNat t.mem.read := by
  induction scan generalizing s with
  | done =>
    obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rsi,v1_rdx,v1_rcx,v1_r8,v1_r9,v1_r10,v1_r11⟩ := runTest ha he h grdi grsi grdx grcx gr8 gr9 gr10 gr11
    rw [ite_eq_left (by omega)] at h1
    obtain ⟨s2,h2,p2,b2,v2_rax⟩ := runDone ha he h1 v1_rcx
    rw [b1] at b2
    obtain ⟨output,stored,frame⟩ := read.finish he (Nat.le_refl _) b2
    exact ⟨s2,h2,p1.join (p2),frame,by rw [Result,ite_eq_left en,v2_rax];exact ⟨rfl,.inl (success he (.inr prior) output stored)⟩⟩
  | @fail idx hi err =>
    obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rsi,v1_rdx,v1_rcx,v1_r8,v1_r9,v1_r10,v1_r11⟩ := runTest ha he h grdi grsi grdx grcx gr8 gr9 gr10 gr11
    rw [ite_eq_right (by omega)] at h1
    have read1 : Progress m a s1.mem.read idx := by rw [b1];exact read
    obtain ⟨s2,h2,p2,b2,v2_rdi,v2_rsi,v2_rdx,v2_rcx,v2_r8,v2_r9,v2_r10,v2_r11⟩ := doRow ha he read1 hi nz h1 v1_rdi v1_rsi v1_rdx v1_rcx v1_r8 v1_r9 v1_r10 v1_r11
    rw [ite_eq_left err] at h2 b2
    rw [← List.append_assoc]
    rw [show eventsLog e a (.test :: _) = testLog e a ++ eventsLog e a _ from rfl,appLog]
    rw [show eventsData e a (.test :: _) = testData e a ++ eventsData e a _ from rfl,appData]
    obtain ⟨s3,h3,p3,b3,v3_rax⟩ := runInvalid ha he h2 v2_rcx
    obtain ⟨output,stored,frame⟩ := b2.finish he (Nat.le_of_lt hi) b3
    exact ⟨s3,h3,p1.join (p2.join (p3)),frame,by rw [Result,ite_eq_left en,v3_rax];exact ⟨rfl,.inr (rejected he nz hi prior err output stored)⟩⟩
  | @more idx last l hi ok tail ih =>
    obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rsi,v1_rdx,v1_rcx,v1_r8,v1_r9,v1_r10,v1_r11⟩ := runTest ha he h grdi grsi grdx grcx gr8 gr9 gr10 gr11
    rw [ite_eq_right (by omega)] at h1
    have read1 : Progress m a s1.mem.read idx := by rw [b1];exact read
    obtain ⟨s2,h2,p2,b2,v2_rdi,v2_rsi,v2_rdx,v2_rcx,v2_r8,v2_r9,v2_r10,v2_r11⟩ := doRow ha he read1 hi nz h1 v1_rdi v1_rsi v1_rdx v1_rcx v1_r8 v1_r9 v1_r10 v1_r11
    rw [ite_eq_right ok] at h2 b2
    rw [← List.append_assoc]
    rw [show eventsLog e a (.test :: _) = testLog e a ++ eventsLog e a _ from rfl,appLog]
    rw [show eventsData e a (.test :: _) = testData e a ++ eventsData e a _ from rfl,appData]
    obtain ⟨s3,h3,p3,b3,v3_rdi,v3_rsi,v3_rdx,v3_rcx,v3_r8,v3_r9,v3_r10,v3_r11⟩ := runNext ha he hi h2 v2_rdi v2_rsi v2_rdx v2_rcx v2_r8 v2_r9 v2_r10 v2_r11
    rw [← b3] at b2
    obtain ⟨s4,h4,p4,b4,res⟩ := ih b2 (nextValid prior ok) h3 v3_rdi v3_rsi v3_rdx v3_rcx v3_r8 v3_r9 v3_r10 v3_r11
    exact ⟨s4,h4,p1.join (p2.join (p3.join (p4))),b4,res⟩

end Lantern.Proofs.X86_64.ProcessInactivityUpdates

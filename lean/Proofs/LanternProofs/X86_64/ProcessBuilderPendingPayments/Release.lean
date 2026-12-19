import LanternProofs.X86_64.ProcessBuilderPendingPayments.Copy
import LanternProofs.BuilderPaymentsSchedule
import LanternProofs.BuilderPaymentsRotation
import LanternProofs.X86_64.ProcessBuilderPendingPayments.Rotation

namespace Lantern.Proofs.X86_64.ProcessBuilderPendingPayments

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.ProcessBuilderPendingPayments
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.ProcessBuilderPendingPayments
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)

variable {acc : Nat}

variable {path : Tape}

theorem releaseAll (ha : admitted e m a) (he : Entry m a) (en : sufficient a) (ok : total a < 2^64)
    (hpr : Progress m a s.mem.read idx) (fuel : idx+n = slots a)
    (h : Ready e a s (if idx < slots a then 218 else 286))
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (pay a (7 * idx)))
    (grdx : s.regs.get .rdx = addr (slots a - idx))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr8 : s.regs.get .r8 = addr (quorum a))
    (gr9 : s.regs.get .r9 = addr (entryAt a (a.count+(indices a idx).length)))
    (gr10 : s.regs.get .r10 = addr (a.count+(indices a idx).length)) :
    ∃ t, Ready e a t 340 ∧
      Segment e s t (eventsLog e a (releasesAt a n idx)) (eventsData e a (releasesAt a n idx)) ∧
      Unchanged m a t.mem.read ∧
      Result m a (t.regs.get .rax).toNat t.mem.read := by
  induction n generalizing idx s with
  | zero =>
    rw [ite_eq_right (by omega)] at h
    have eq : idx = slots a := by omega
    subst idx
    obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rcx,v1_rsi⟩ := runCount ha he en h grdi grcx grsi gr10
    obtain ⟨s2,h2,p2,b2,v2_rdi,v2_rsi,v2_rdx,v2_rcx,v2_r8⟩ := runPrepare ha he h1 v1_rdi v1_rcx v1_rsi
    have rot := startRotation he en hpr b1
    rw [← b2] at rot
    have ht : Ready e a s2 (if 0 < 7*slots a then 309 else 335) := by rw [ite_eq_left (by have := slotBounds a;omega)];exact h2
    obtain ⟨s3,h3,p3,b3,res⟩ := rotateAll ha he en ok rot (Nat.zero_add _) ht v2_rdi v2_rsi v2_rdx v2_rcx v2_r8
    exact ⟨s3,h3,p1.join (p2.join (p3)),b3,res⟩
  | succ n ih =>
    have hi : idx < slots a := by omega
    rw [ite_eq_left hi] at h
    rw [releasesAt]
    obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rsi,v1_rdx,v1_rcx,v1_r8,v1_r9,v1_r10⟩ := runWeight ha he (hpr.words _ (by omega)) hi ok h grdi grsi grdx grcx gr8 gr9 gr10
    have pre : Progress m a s1.mem.read idx := by rw [b1];exact hpr
    by_cases c1 : weight a idx < quorum a
    · rw [ite_eq_left c1] at h1
      rw [ite_eq_left c1]
      have no : accepted a idx ≠ true := by simp [accepted,Nat.not_le.mpr c1]
      obtain ⟨s2,h2,p2,b2,v2_rdi,v2_rsi,v2_rdx,v2_rcx,v2_r8,v2_r9,v2_r10⟩ := runBump ha he hi h1 v1_rdi v1_rsi v1_rdx v1_rcx v1_r8 v1_r9 v1_r10
      have nx := pre.skip no
      rw [← b2] at nx
      have eq := excluded no
      rw [← eq] at v2_r9
      rw [← eq] at v2_r10
      obtain ⟨s3,h3,p3,b3,res⟩ := ih nx (by omega) h2 v2_rdi v2_rsi v2_rdx v2_rcx v2_r8 v2_r9 v2_r10
      exact ⟨s3,h3,p1.join (p2.join (p3)),b3,res⟩
    rw [ite_eq_right c1] at h1
    rw [ite_eq_right c1,List.cons_append]
    have yes : accepted a idx = true := by simp [accepted,Nat.le_of_not_gt c1]
    obtain ⟨s2,h2,p2,b2,v2_rdi,v2_rsi,v2_rdx,v2_rcx,v2_r8,v2_r9,v2_r10⟩ := copyAll ha he en pre hi yes h1 v1_rdi v1_rsi v1_rdx v1_rcx v1_r8 v1_r9 v1_r10
    obtain ⟨s3,h3,p3,b3,v3_rdi,v3_rsi,v3_rdx,v3_rcx,v3_r8,v3_r9,v3_r10⟩ := runBump ha he hi h2 v2_rdi v2_rsi v2_rdx v2_rcx v2_r8 v2_r9 v2_r10
    rw [← b3] at b2
    obtain ⟨s4,h4,p4,b4,res⟩ := ih b2 (by omega) h3 v3_rdi v3_rsi v3_rdx v3_rcx v3_r8 v3_r9 v3_r10
    rw [show eventsLog e a (.weight idx :: _) = weightLog e a idx ++ eventsLog e a _ from rfl,appLog]
    rw [show eventsData e a (.weight idx :: _) = weightData e a idx ++ eventsData e a _ from rfl,appData]
    exact ⟨s4,h4,p1.join (p2.join (p3.join (p4))),b4,res⟩

end Lantern.Proofs.X86_64.ProcessBuilderPendingPayments

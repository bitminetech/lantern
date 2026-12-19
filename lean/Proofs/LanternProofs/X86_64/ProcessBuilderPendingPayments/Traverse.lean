import LanternProofs.BuilderPaymentsSchedule
import LanternProofs.BuilderPaymentsRotation
import LanternProofs.X86_64.ProcessBuilderPendingPayments.Settle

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

theorem traverseAll (ha : admitted e m a) (he : Entry m a) (en : sufficient a)
    (fuel : idx+n = a.validators) (small : acc < 2^64) (sumEq : acc+sum a n idx = total a)
    (orig : s.mem.read = m)
    (h : Ready e a s 112)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (entryAt a a.count))
    (gr10 : s.regs.get .r10 = addr (a.count))
    (gr8 : s.regs.get .r8 = addr (a.validators - idx))
    (grsi : s.regs.get .rsi = addr (record a idx))
    (grdx : s.regs.get .rdx = addr (current a))
    (gr11 : s.regs.get .r11 = addr (acc)) :
    ∃ t, Ready e a t (returnAt (lastFor a)) ∧
      Segment e s t (eventsLog e a (scan a n idx acc)) (eventsData e a (scan a n idx acc)) ∧
      Unchanged m a t.mem.read ∧
      Result m a (t.regs.get .rax).toNat t.mem.read := by
  induction n generalizing idx acc s with
  | zero =>
    rw [sum,Nat.add_zero] at sumEq
    subst acc
    rw [lastFor,ite_eq_right (Nat.not_le.mpr small)]
    obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rcx,v1_r9,v1_r10,v1_r8,v1_rsi,v1_rdx,v1_r11⟩ := runTest ha he h grdi grcx gr9 gr10 gr8 grsi grdx gr11
    rw [ite_eq_left (by omega)] at h1
    have o1 : s1.mem.read = m := by rw [b1,orig]
    obtain ⟨s2,h2,p2,b2,res⟩ := settleAll ha he en small o1 h1 v1_rdi v1_rcx v1_r9 v1_r10 v1_r11
    exact ⟨s2,h2,p1.join (p2),b2,res⟩
  | succ n ih =>
    have hi : idx < a.validators := by omega
    rw [sum,term] at sumEq
    rw [scan]
    obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rcx,v1_r9,v1_r10,v1_r8,v1_rsi,v1_rdx,v1_r11⟩ := runTest ha he h grdi grcx gr9 gr10 gr8 grsi grdx gr11
    rw [ite_eq_right (by omega)] at h1
    have o1 : s1.mem.read = m := by rw [b1,orig]
    obtain ⟨s2,h2,p2,b2,v2_rdi,v2_rcx,v2_r9,v2_r10,v2_r8,v2_rsi,v2_rdx,v2_r11⟩ := runActivation ha he o1 hi h1 v1_rdi v1_rcx v1_r9 v1_r10 v1_r8 v1_rsi v1_rdx v1_r11
    by_cases c2 : current a < (a.activation idx).toNat
    · rw [ite_eq_left c2] at h2
      rw [ite_eq_left c2]
      rw [ite_eq_right (show ¬active a idx by unfold active;omega)] at sumEq
      obtain ⟨s3,h3,p3,b3,v3_rdi,v3_rcx,v3_r9,v3_r10,v3_r8,v3_rsi,v3_rdx,v3_r11⟩ := runNext ha he hi h2 v2_rdi v2_rcx v2_r9 v2_r10 v2_r8 v2_rsi v2_rdx v2_r11
      have o3 : s3.mem.read = m := by rw [b3,b2,b1,orig]
      obtain ⟨s4,h4,p4,b4,res⟩ := ih (idx:=idx+1) (acc:=acc) (by omega) small (by omega) o3 h3 v3_rdi v3_rcx v3_r9 v3_r10 v3_r8 v3_rsi v3_rdx v3_r11
      exact ⟨s4,h4,p1.join (p2.join (p3.join (p4))),b4,res⟩
    rw [ite_eq_right c2] at h2
    rw [ite_eq_right c2]
    have o2 : s2.mem.read = m := by rw [b2,b1,orig]
    obtain ⟨s3,h3,p3,b3,v3_rdi,v3_rcx,v3_r9,v3_r10,v3_r8,v3_rsi,v3_rdx,v3_r11⟩ := runExit ha he o2 hi h2 v2_rdi v2_rcx v2_r9 v2_r10 v2_r8 v2_rsi v2_rdx v2_r11
    by_cases c3 : (a.exitEpoch idx).toNat ≤ current a
    · rw [ite_eq_left c3] at h3
      rw [ite_eq_left c3]
      rw [ite_eq_right (show ¬active a idx by unfold active;omega)] at sumEq
      obtain ⟨s4,h4,p4,b4,v4_rdi,v4_rcx,v4_r9,v4_r10,v4_r8,v4_rsi,v4_rdx,v4_r11⟩ := runNext ha he hi h3 v3_rdi v3_rcx v3_r9 v3_r10 v3_r8 v3_rsi v3_rdx v3_r11
      have o4 : s4.mem.read = m := by rw [b4,b3,b2,b1,orig]
      obtain ⟨s5,h5,p5,b5,res⟩ := ih (idx:=idx+1) (acc:=acc) (by omega) small (by omega) o4 h4 v4_rdi v4_rcx v4_r9 v4_r10 v4_r8 v4_rsi v4_rdx v4_r11
      exact ⟨s5,h5,p1.join (p2.join (p3.join (p4.join (p5)))),b5,res⟩
    rw [ite_eq_right c3] at h3
    rw [ite_eq_right c3]
    rw [ite_eq_left (show active a idx by unfold active;omega)] at sumEq
    have o3 : s3.mem.read = m := by rw [b3,b2,b1,orig]
    obtain ⟨s4,h4,p4,b4,v4_rdi,v4_rcx,v4_r9,v4_r10,v4_r8,v4_rsi,v4_rdx,v4_r11⟩ := runSum ha he o3 hi small h3 v3_rdi v3_rcx v3_r9 v3_r10 v3_r8 v3_rsi v3_rdx v3_r11
    by_cases c4 : 2^64 ≤ acc+(a.effective idx).toNat
    · rw [ite_eq_left c4] at h4
      rw [ite_eq_left c4]
      have bad : 2^64 ≤ total a := by omega
      rw [lastFor,ite_eq_left bad]
      obtain ⟨s5,h5,p5,b5,v5_rax⟩ := runInvalid ha he h4 v4_rcx
      have o4 : s4.mem.read = m := by rw [b4,b3,b2,b1,orig]
      rw [o4] at b5
      obtain ⟨fr,res⟩ := overflow he en bad b5
      exact ⟨s5,h5,p1.join (p2.join (p3.join (p4.join (p5)))),fr,by rw [v5_rax];exact res⟩
    rw [ite_eq_right c4] at h4
    rw [ite_eq_right c4]
    obtain ⟨s5,h5,p5,b5,v5_rdi,v5_rcx,v5_r9,v5_r10,v5_r8,v5_rsi,v5_rdx,v5_r11⟩ := runNext ha he hi h4 v4_rdi v4_rcx v4_r9 v4_r10 v4_r8 v4_rsi v4_rdx v4_r11
    have o5 : s5.mem.read = m := by rw [b5,b4,b3,b2,b1,orig]
    obtain ⟨s6,h6,p6,b6,res⟩ := ih (idx:=idx+1) (acc:=acc+(a.effective idx).toNat) (by omega) (by omega) (by omega) o5 h5 v5_rdi v5_rcx v5_r9 v5_r10 v5_r8 v5_rsi v5_rdx v5_r11
    exact ⟨s6,h6,p1.join (p2.join (p3.join (p4.join (p5.join (p6))))),b6,res⟩

end Lantern.Proofs.X86_64.ProcessBuilderPendingPayments

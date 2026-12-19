import LanternProofs.BuilderPaymentsSchedule
import LanternProofs.BuilderPaymentsRotation
import LanternProofs.X86_64.ProcessBuilderPendingPayments.Release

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

theorem settleAll (ha : admitted e m a) (he : Entry m a) (en : sufficient a) (ok : total a < 2^64)
    (orig : s.mem.read = m)
    (h : Ready e a s 161)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (entryAt a a.count))
    (gr10 : s.regs.get .r10 = addr (a.count))
    (gr11 : s.regs.get .r11 = addr (total a)) :
    ∃ t, Ready e a t 340 ∧
      Segment e s t (eventsLog e a (settle a)) (eventsData e a (settle a)) ∧
      Unchanged m a t.mem.read ∧
      Result m a (t.regs.get .rax).toNat t.mem.read := by
  obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rcx,v1_r9,v1_r10,v1_r11,v1_rax⟩ := runFloor ha he ok h grdi grcx gr9 gr10 gr11
  unfold settle
  by_cases c1 : 1000000000 ≤ total a
  · rw [ite_eq_left c1] at h1
    rw [ite_eq_left c1]
    obtain ⟨s2,h2,p2,b2,v2_rdi,v2_rcx,v2_r9,v2_r10,v2_rax,v2_r8,v2_rdx⟩ := runScale ha he ok h1 v1_rdi v1_rcx v1_r9 v1_r10 v1_r11
    obtain ⟨s3,h3,p3,b3,v3_rdi,v3_rcx,v3_r9,v3_r10,v3_r8⟩ := runDivide ha he ok h2 v2_rdi v2_rcx v2_r9 v2_r10 v2_rax v2_r8 v2_rdx
    have eq : scaled a (total a) / 10 = quorum a := by
      unfold quorum BuilderPaymentQuorum.quorum scaled unit slots
      rw [Nat.max_eq_right c1,Nat.mul_comm]
    rw [eq] at v3_r8
    obtain ⟨s4,h4,p4,b4,v4_rdi,v4_rsi,v4_rdx,v4_rcx,v4_r8,v4_r9,v4_r10⟩ := runWindow ha he h3 v3_rdi v3_rcx v3_r9 v3_r10 v3_r8
    have o4 : s4.mem.read = m := by rw [b4,b3,b2,b1,orig]
    have pre : Progress m a s4.mem.read 0 := by rw [o4];exact Lantern.Proofs.ProcessBuilderPendingPayments.begin he
    have ht : Ready e a s4 (if 0 < slots a then 218 else 286) := by rw [ite_eq_left (by have := slotBounds a;omega)];exact h4
    obtain ⟨s5,h5,p5,b5,res⟩ := releaseAll ha he en ok pre (Nat.zero_add _) ht v4_rdi v4_rsi v4_rdx v4_rcx v4_r8 v4_r9 v4_r10
    exact ⟨s5,h5,p1.join (p2.join (p3.join (p4.join (p5)))),b5,res⟩
  rw [ite_eq_right c1] at h1
  rw [ite_eq_right c1]
  obtain ⟨s2,h2,p2,b2,v2_rdi,v2_rcx,v2_r9,v2_r10,v2_r11⟩ := runRaise ha he h1 v1_rdi v1_rcx v1_r9 v1_r10 v1_rax
  obtain ⟨s3,h3,p3,b3,v3_rdi,v3_rcx,v3_r9,v3_r10,v3_rax,v3_r8,v3_rdx⟩ := runScale ha he (show 1000000000 < 2^64 by decide) h2 v2_rdi v2_rcx v2_r9 v2_r10 v2_r11
  obtain ⟨s4,h4,p4,b4,v4_rdi,v4_rcx,v4_r9,v4_r10,v4_r8⟩ := runDivide ha he (show 1000000000 < 2^64 by decide) h3 v3_rdi v3_rcx v3_r9 v3_r10 v3_rax v3_r8 v3_rdx
  have eq : scaled a 1000000000 / 10 = quorum a := by
    unfold quorum BuilderPaymentQuorum.quorum scaled unit slots
    rw [Nat.max_eq_left (by omega),Nat.mul_comm]
  rw [eq] at v4_r8
  obtain ⟨s5,h5,p5,b5,v5_rdi,v5_rsi,v5_rdx,v5_rcx,v5_r8,v5_r9,v5_r10⟩ := runWindow ha he h4 v4_rdi v4_rcx v4_r9 v4_r10 v4_r8
  have o5 : s5.mem.read = m := by rw [b5,b4,b3,b2,b1,orig]
  have pre : Progress m a s5.mem.read 0 := by rw [o5];exact Lantern.Proofs.ProcessBuilderPendingPayments.begin he
  have ht : Ready e a s5 (if 0 < slots a then 218 else 286) := by rw [ite_eq_left (by have := slotBounds a;omega)];exact h5
  obtain ⟨s6,h6,p6,b6,res⟩ := releaseAll ha he en ok pre (Nat.zero_add _) ht v5_rdi v5_rsi v5_rdx v5_rcx v5_r8 v5_r9 v5_r10
  exact ⟨s6,h6,p1.join (p2.join (p3.join (p4.join (p5.join (p6))))),b6,res⟩

end Lantern.Proofs.X86_64.ProcessBuilderPendingPayments

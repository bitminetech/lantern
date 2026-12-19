import LanternProofs.BuilderPaymentsSchedule
import LanternProofs.BuilderPaymentsRotation
import LanternProofs.X86_64.ProcessBuilderPendingPayments.Logs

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

theorem rotateAll (ha : admitted e m a) (he : Entry m a) (en : sufficient a) (ok : total a < 2^64)
    (rot : Rotating m a s.mem.read idx) (fuel : idx+n = 7*slots a)
    (h : Ready e a s (if idx < 7*slots a then 309 else 335))
    (grdi : s.regs.get .rdi = addr (pay a idx))
    (grsi : s.regs.get .rsi = addr (pay a (7*slots a + idx)))
    (grdx : s.regs.get .rdx = addr (7*slots a - idx))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr8 : s.regs.get .r8 = addr (0)) :
    ∃ t, Ready e a t 340 ∧
      Segment e s t (eventsLog e a (rotation n idx)) (eventsData e a (rotation n idx)) ∧
      Unchanged m a t.mem.read ∧
      Result m a (t.regs.get .rax).toNat t.mem.read := by
  induction n generalizing idx s with
  | zero =>
    rw [ite_eq_right (by omega)] at h
    obtain ⟨s1,h1,p1,b1,v1_rax⟩ := runDone ha he h grcx gr8
    have eq : idx = 7*slots a := by omega
    rw [eq] at rot
    obtain ⟨fr,res⟩ := finish he en ok rot b1
    exact ⟨s1,h1,p1,fr,by rw [v1_rax];exact res⟩
  | succ n ih =>
    have hi : idx < 7*slots a := by omega
    rw [ite_eq_left hi] at h
    obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rsi,v1_rdx,v1_rcx,v1_r8,v1_rax⟩ := runRead ha he (rot.read hi) hi h grdi grsi grdx grcx gr8
    obtain ⟨s2,h2,p2,b2,v2_rdi,v2_rsi,v2_rdx,v2_rcx,v2_r8⟩ := runWrite ha he hi h1 v1_rdi v1_rsi v1_rdx v1_rcx v1_r8 v1_rax
    obtain ⟨s3,h3,p3,b3,v3_rdi,v3_rsi,v3_rdx,v3_rcx,v3_r8⟩ := runClear ha he hi h2 v2_rdi v2_rsi v2_rdx v2_rcx v2_r8
    obtain ⟨s4,h4,p4,b4,v4_rdi,v4_rsi,v4_rdx,v4_rcx,v4_r8⟩ := runRotate ha he hi h3 v3_rdi v3_rsi v3_rdx v3_rcx v3_r8
    rw [b1] at b2
    have nx := rot.push he en hi b2 b3
    rw [← b4] at nx
    obtain ⟨s5,h5,p5,b5,res⟩ := ih nx (by omega) h4 v4_rdi v4_rsi v4_rdx v4_rcx v4_r8
    exact ⟨s5,h5,p1.join (p2.join (p3.join (p4.join (p5)))),b5,res⟩

end Lantern.Proofs.X86_64.ProcessBuilderPendingPayments

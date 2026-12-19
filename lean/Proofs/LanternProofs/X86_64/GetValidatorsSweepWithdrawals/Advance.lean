import LanternProofs.X86_64.GetValidatorsSweepWithdrawals.ReadFlag
import LanternProofs.ValidatorSweepAmounts
import LanternProofs.GetValidatorsSweepWithdrawals
import LanternProofs.X86_64.GetValidatorsSweepWithdrawals.Visit

namespace Lantern.Proofs.X86_64.GetValidatorsSweepWithdrawals

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetValidatorsSweepWithdrawals
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.GetValidatorsSweepWithdrawals
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2800000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Reference.GetBuilderWithdrawals (listBytes maxCount)
open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero)
open Lantern.Reference.GetIndexForNewBuilder (u64At_lt)
open EthLib.Consensus (Withdrawal)
variable {ws : Array Withdrawal} {next : UInt64} {sum : UInt64} {j : Nat}


open Lantern.Reference.GetBuilderWithdrawals (Answer)
variable {path : Tape} {ans : Answer} {pos : Nat} {batch : Batch}

variable {res : Option UInt64} {xs : List Withdrawal}

theorem advanceIndex (ha : admitted e m a) (he : Entry m a)
    (hi : idx < a.validators) (inc : k+1 < 2^64)
    (pub : Published m a s.mem.read ws next k) (small : ws.size ≤ limit a)
    (h : Ready e a s 449)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (a.prior))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (idx)) :
    ∃ t, Ready e a t 74 ∧
      Segment e s t (eventsLog e a (advanceSteps a idx)) (eventsData e a (advanceSteps a idx)) ∧
      Published m a t.mem.read ws next (k+1) ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rdx = addr (a.prior) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (advance idx a.validators) := by
  obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rdx,v1_r8,v1_r9⟩ := runCycle ha he pub small hi h grdi grdx gr8 gr9
  have pub1 : Published m a s1.mem.read ws next k := by rw [b1];exact pub
  unfold advance advanceSteps
  by_cases ok : idx+1 < a.validators
  · rw [ite_eq_left ok] at h1
    simp only [ite_eq_left ok]
    obtain ⟨s3,h3,p3,b3,v3_rdi,v3_rdx,v3_r8,v3_r9⟩ := runIncrement ha he inc pub1 small h1 v1_rdi v1_rdx v1_r8 v1_r9
    exact ⟨s3,h3,p1.join (p3),b3,v3_rdi,v3_rdx,v3_r8,v3_r9⟩
  · rw [ite_eq_right ok] at h1
    simp only [ite_eq_right ok]
    obtain ⟨s2,h2,p2,b2,v2_rdi,v2_rdx,v2_r8,v2_r9⟩ := runWrap ha he pub1 small h1 v1_rdi v1_rdx v1_r8
    have pub2 : Published m a s2.mem.read ws next k := by rw [b2];exact pub1
    obtain ⟨s3,h3,p3,b3,v3_rdi,v3_rdx,v3_r8,v3_r9⟩ := runIncrement ha he inc pub2 small h2 v2_rdi v2_rdx v2_r8 v2_r9
    exact ⟨s3,h3,p1.join (p2.join (p3)),b3,v3_rdi,v3_rdx,v3_r8,v3_r9⟩

end Lantern.Proofs.X86_64.GetValidatorsSweepWithdrawals

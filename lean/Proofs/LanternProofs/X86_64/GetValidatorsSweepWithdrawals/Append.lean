import LanternProofs.X86_64.GetValidatorsSweepWithdrawals.ReadFlag
import LanternProofs.ValidatorSweepAmounts
import LanternProofs.GetValidatorsSweepWithdrawals
import LanternProofs.X86_64.GetValidatorsSweepWithdrawals.Logs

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

theorem appendRow (ha : admitted e m a) (he : Entry m a)
    (hi : idx < a.validators) (space : ws.size < limit a)
    (succ : next.toNat+1 < 2^64) {amount : UInt64}
    (pub : Published m a s.mem.read ws next k)
    (h : Ready e a s 395)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (a.prior))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (idx))
    (gr11 : s.regs.get .r11 = addr ((named idx).toNat))
    (grsi : s.regs.get .rsi = addr (amount.toNat))
    (grcx : s.regs.get .rcx = addr (source a idx))
    (gr10 : s.regs.get .r10 = addr (dest a ws.size))
    (grax : s.regs.get .rax = addr (next.toNat)) :
    ∃ t, Ready e a t 449 ∧
      Segment e s t (eventsLog e a (stores idx ws.size)) (eventsData e a (stores idx ws.size)) ∧
      Published m a t.mem.read (ws.push (pay m a idx next amount)) (next+1) k ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rdx = addr (a.prior) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (idx) := by
  obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rdx,v1_r8,v1_r9,v1_rcx,v1_r10⟩ := runPay ha he space succ h grdi grdx gr8 gr9 gr11 grsi grcx gr10 grax
  have rd1 := started b1 (frame pub (Nat.le_of_lt space)) space
  obtain ⟨s2,h2,p2,b2,v2_rdi,v2_rdx,v2_r8,v2_r9,v2_rcx,v2_r10⟩ := runAddress0 ha he space hi rd1 h1 v1_rdi v1_rdx v1_r8 v1_r9 v1_rcx v1_r10
  have rd2 := rd1.step (destSpan he space (off:=56) (n:=8) (by decide) (by decide)) b2
  obtain ⟨s3,h3,p3,b3,v3_rdi,v3_rdx,v3_r8,v3_r9,v3_rcx,v3_r10⟩ := runAddress1 ha he space hi rd2 h2 v2_rdi v2_rdx v2_r8 v2_r9 v2_rcx v2_r10
  have rd3 := rd2.step (destSpan he space (off:=64) (n:=8) (by decide) (by decide)) b3
  obtain ⟨s4,h4,p4,b4,v4_rdi,v4_rdx,v4_r8,v4_r9⟩ := runAddress2 ha he space hi rd3 h3 v3_rdi v3_rdx v3_r8 v3_r9 v3_rcx v3_r10
  have written := finishWords he space b1 b2 b3 b4
  obtain ⟨s5,h5,p5,b5,v5_rdi,v5_rdx,v5_r8,v5_r9⟩ := runBump ha he space (countBefore he pub written) h4 v4_rdi v4_rdx v4_r8 v4_r9
  exact ⟨s5,h5,p1.join (p2.join (p3.join (p4.join (p5)))),complete he pub space succ written b5,v5_rdi,v5_rdx,v5_r8,v5_r9⟩

end Lantern.Proofs.X86_64.GetValidatorsSweepWithdrawals

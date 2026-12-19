import LanternProofs.X86_64.GetValidatorsSweepWithdrawals.ReadFlag
import LanternProofs.ValidatorSweepAmounts
import LanternProofs.GetValidatorsSweepWithdrawals
import LanternProofs.X86_64.GetValidatorsSweepWithdrawals.Append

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

variable {choice : Choice} {amount : UInt64}

theorem issuePayment (ha : admitted e m a) (he : Entry m a)
    (send : Send m a idx ws next amount choice path) (hi : idx < a.validators)
    (space : ws.size < limit a)
    (pub : Published m a s.mem.read ws next k) (small : ws.size ≤ limit a)
    (h : Ready e a s 366)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (a.prior))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (idx))
    (gr11 : s.regs.get .r11 = addr ((named idx).toNat))
    (grsi : s.regs.get .rsi = addr (amount.toNat))
    (grcx : s.regs.get .rcx = addr (source a idx)) :
    ∃ t, Ready e a t (if choice.isSome then 449 else 503) ∧
      Segment e s t (eventsLog e a (path)) (eventsData e a (path)) ∧
      Lantern.Proofs.GetValidatorsSweepWithdrawals.Frame m a t.mem.read ∧
      (∀ z, choice = some z → Published m a t.mem.read z.1 z.2 k ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rdx = addr (a.prior) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (idx)) := by
  obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rdx,v1_r8,v1_r9,v1_r11,v1_rsi,v1_rcx,v1_r10,v1_rax⟩ := runCheck ha he pub small h grdi grdx gr8 gr9 gr11 grsi grcx
  have pub1 : Published m a s1.mem.read ws next k := by rw [b1];exact pub
  cases send with
  | fail last =>
    rw [ite_eq_left last] at h1
    exact ⟨s1,h1,p1,frame pub1 small,by simp⟩
  | make fit =>
    rw [ite_eq_right (show next.toNat ≠ 2^64-1 by omega)] at h1
    obtain ⟨s2,h2,p2,b2,v2_rdi,v2_rdx,v2_r8,v2_r9⟩ := appendRow ha he hi space fit pub1 h1 v1_rdi v1_rdx v1_r8 v1_r9 v1_r11 v1_rsi v1_rcx v1_r10 v1_rax
    exact ⟨s2,h2,p1.join (p2),frame b2 (by rw [Array.size_push];omega),by intro z hz;cases hz;exact ⟨b2,v2_rdi,v2_rdx,v2_r8,v2_r9⟩⟩

end Lantern.Proofs.X86_64.GetValidatorsSweepWithdrawals

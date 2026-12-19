import LanternProofs.PartialSweepAmounts
import LanternProofs.GetPendingPartialWithdrawals
import LanternProofs.X86_64.GetPendingPartialWithdrawals.Flags

namespace Lantern.Proofs.X86_64.GetPendingPartialWithdrawals

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetPendingPartialWithdrawals
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.GetPendingPartialWithdrawals
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Reference.GetBuilderWithdrawals (listBytes maxCount)
open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero)
open Lantern.Reference.GetIndexForNewBuilder (u64At_lt)
open EthLib.Consensus (Withdrawal)
variable {ws : Array Withdrawal} {next : UInt64} {sum : UInt64} {j : Nat}

def cycleLog (e : Env) (_a : Args) : Log := [
    entry e 435 i435]

def cycleData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runCycle (ha : admitted e m a) (_he : Entry m a)
    (pub : Published m a s.mem.read ws next k) (small : ws.size ≤ limit a)
    (h : Ready e a s 435)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (a.prior))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (pending a k)) :
    ∃ t, Ready e a t 439 ∧
      Segment e s t (cycleLog e a) (cycleData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rdx = addr (a.prior) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (pending a (k+1)) := by
  let s435 := s
  have h435 : Ready e a s435 435 := h
  have b435 : s435.mem.read = s.mem.read := rfl
  have hk := pub.done.1
  have read := frame pub small
  generalize st435 : step i435 s435 = s439
  obtain ⟨pc435,l435,df435,m435,d435,r435⟩ := exec435 h435.live st435.symm
  have p435 := single ha h435 i435 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st435.symm (xs:=[]) rfl
  have h439 : Ready e a s439 439 := h435.move pc435 l435 df435 m435 .r9 (by simp [sysvCalleeSaved])
    r435 (by rw [r435 _ (by decide)];exact h435.slot)
  have x435 : s439.regs.get .r9 = addr (pending a (k+1)) := by rw [d435,gr9];exact advanceQueue a k
  have b439 : s439.mem.read = s.mem.read := by rw [m435]
  exact ⟨_,
    h439,
    p435,
    b439,
    (by rw [r435 .rdi (by decide), grdi]),
    (by rw [r435 .rdx (by decide), grdx]),
    (by rw [r435 .r8 (by decide), gr8]),
    x435⟩

end Lantern.Proofs.X86_64.GetPendingPartialWithdrawals

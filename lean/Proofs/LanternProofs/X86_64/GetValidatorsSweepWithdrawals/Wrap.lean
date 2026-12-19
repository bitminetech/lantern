import LanternProofs.ValidatorSweepMatching
import LanternProofs.GetValidatorsSweepWithdrawals
import LanternProofs.X86_64.GetValidatorsSweepWithdrawals.Flags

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

def wrapLog (e : Env) (_a : Args) : Log := [
    entry e 462 i462]

def wrapData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runWrap (ha : admitted e m a) (_he : Entry m a)
    (pub : Published m a s.mem.read ws next k) (small : ws.size ≤ limit a)
    (h : Ready e a s 462)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (a.prior))
    (gr8 : s.regs.get .r8 = addr (a.out)) :
    ∃ t, Ready e a t 465 ∧
      Segment e s t (wrapLog e a) (wrapData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rdx = addr (a.prior) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (0) := by
  let s462 := s
  have h462 : Ready e a s462 462 := h
  have b462 : s462.mem.read = s.mem.read := rfl
  have hk := pub.done.1
  have read := frame pub small
  generalize st462 : step i462 s462 = s465
  obtain ⟨pc462,l462,df462,m462,d462,r462⟩ := exec462 h462.live st462.symm
  have p462 := single ha h462 i462 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st462.symm (xs:=[]) rfl
  have h465 : Ready e a s465 465 := h462.move pc462 l462 df462 m462 .r9 (by simp [sysvCalleeSaved])
    r462 (by rw [r462 _ (by decide)];exact h462.slot)
  have x462 : s465.regs.get .r9 = addr (0) := by exact d462
  have b465 : s465.mem.read = s.mem.read := by rw [m462]
  exact ⟨_,
    h465,
    p462,
    b465,
    (by rw [r462 .rdi (by decide), grdi]),
    (by rw [r462 .rdx (by decide), grdx]),
    (by rw [r462 .r8 (by decide), gr8]),
    x462⟩

end Lantern.Proofs.X86_64.GetValidatorsSweepWithdrawals

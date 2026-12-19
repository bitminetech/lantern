import LanternProofs.X86_64.GetValidatorsSweepWithdrawals.ReadFlag
import LanternProofs.ValidatorSweepAmounts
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

def growLog (e : Env) (_a : Args) : Log := [
    entry e 348 i348]

def growData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runGrow (ha : admitted e m a) (_he : Entry m a)
    (pub : Published m a s.mem.read ws next k) (small : ws.size ≤ limit a)
    {amount : UInt64}
    (h : Ready e a s 348)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (a.prior))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (idx))
    (gr11 : s.regs.get .r11 = addr ((named idx).toNat))
    (grsi : s.regs.get .rsi = addr (amount.toNat))
    (grcx : s.regs.get .rcx = addr (source a idx))
    (gr10 : s.regs.get .r10 = addr (32000000000)) :
    ∃ t, Ready e a t 352 ∧
      Segment e s t (growLog e a) (growData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rdx = addr (a.prior) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (idx) ∧
      t.regs.get .r11 = addr ((named idx).toNat) ∧
      t.regs.get .rsi = addr (amount.toNat) ∧
      t.regs.get .rcx = addr (source a idx) ∧
      t.regs.get .r10 = addr (2048000000000) := by
  let s348 := s
  have h348 : Ready e a s348 348 := h
  have b348 : s348.mem.read = s.mem.read := rfl
  have hk := pub.done.1
  have read := frame pub small
  generalize st348 : step i348 s348 = s352
  obtain ⟨pc348,l348,df348,m348,d348,r348⟩ := exec348 h348.live st348.symm
  have p348 := single ha h348 i348 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st348.symm (xs:=[]) rfl
  have h352 : Ready e a s352 352 := h348.move pc348 l348 df348 m348 .r10 (by simp [sysvCalleeSaved])
    r348 (by rw [r348 _ (by decide)];exact h348.slot)
  have x348 : s352.regs.get .r10 = addr (2048000000000) := by rw [d348,gr10];rfl
  have b352 : s352.mem.read = s.mem.read := by rw [m348]
  exact ⟨_,
    h352,
    p348,
    b352,
    (by rw [r348 .rdi (by decide), grdi]),
    (by rw [r348 .rdx (by decide), grdx]),
    (by rw [r348 .r8 (by decide), gr8]),
    (by rw [r348 .r9 (by decide), gr9]),
    (by rw [r348 .r11 (by decide), gr11]),
    (by rw [r348 .rsi (by decide), grsi]),
    (by rw [r348 .rcx (by decide), grcx]),
    x348⟩

end Lantern.Proofs.X86_64.GetValidatorsSweepWithdrawals

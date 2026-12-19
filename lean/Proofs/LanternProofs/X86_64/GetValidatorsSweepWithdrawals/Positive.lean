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

def positiveLog (e : Env) (_a : Args) : Log := [
    entry e 321 i321,
    entry e 324 i324]

def positiveData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runPositive (ha : admitted e m a) (_he : Entry m a)
    (pub : Published m a s.mem.read ws next k) (small : ws.size ≤ limit a)
    {amount : UInt64}
    (h : Ready e a s 321)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (a.prior))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (idx))
    (gr11 : s.regs.get .r11 = addr ((named idx).toNat))
    (grsi : s.regs.get .rsi = addr (amount.toNat))
    (grcx : s.regs.get .rcx = addr (source a idx)) :
    ∃ t, Ready e a t (if amount = 0 then 449 else 326) ∧
      Segment e s t (positiveLog e a) (positiveData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rdx = addr (a.prior) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (idx) ∧
      t.regs.get .r11 = addr ((named idx).toNat) ∧
      t.regs.get .rsi = addr (amount.toNat) ∧
      t.regs.get .rcx = addr (source a idx) := by
  let s321 := s
  have h321 : Ready e a s321 321 := h
  have b321 : s321.mem.read = s.mem.read := rfl
  have hk := pub.done.1
  have read := frame pub small
  generalize st321 : step i321 s321 = s324
  obtain ⟨pc321,l321,df321,m321,zf321,r321⟩ := exec321 h321.live st321.symm
  have p321 := single ha h321 i321 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st321.symm (xs:=[]) rfl
  have h324 : Ready e a s324 324 := h321.store pc321 l321 df321 r321 (by unfold Frame;rw [m321];exact h321.frame) rfl
  have b324 : s324.mem.read = s.mem.read := by rw [m321]
  obtain ⟨s326,h326,p324,m324,r324⟩ := branch324 ha h324 (amount = 0) (by
      simp only [Cc.eval,zf321,beq_iff_eq];rw [grsi];exact amountZero amount)
  have b326 : s326.mem.read = s.mem.read := by rw [m324];exact b324
  exact ⟨_,
    h326,
    (p321.join p324),
    b326,
    (by rw [r324, r321, grdi]),
    (by rw [r324, r321, grdx]),
    (by rw [r324, r321, gr8]),
    (by rw [r324, r321, gr9]),
    (by rw [r324, r321, gr11]),
    (by rw [r324, r321, grsi]),
    (by rw [r324, r321, grcx])⟩

end Lantern.Proofs.X86_64.GetValidatorsSweepWithdrawals

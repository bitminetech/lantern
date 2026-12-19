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

def reduceLog (e : Env) (_a : Args) : Log := [
    entry e 363 i363]

def reduceData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runReduce (ha : admitted e m a) (_he : Entry m a)
    (pub : Published m a s.mem.read ws next k) (small : ws.size ≤ limit a)
    {amount : UInt64}
    (more : ceilingAt m a idx < amount.toNat)
    (h : Ready e a s 363)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (a.prior))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (idx))
    (gr11 : s.regs.get .r11 = addr ((named idx).toNat))
    (grsi : s.regs.get .rsi = addr (amount.toNat))
    (grcx : s.regs.get .rcx = addr (source a idx))
    (gr10 : s.regs.get .r10 = addr (ceilingAt m a idx)) :
    ∃ t, Ready e a t 366 ∧
      Segment e s t (reduceLog e a) (reduceData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rdx = addr (a.prior) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (idx) ∧
      t.regs.get .r11 = addr ((named idx).toNat) ∧
      t.regs.get .rsi = addr ((amount-UInt64.ofNat (ceilingAt m a idx)).toNat) ∧
      t.regs.get .rcx = addr (source a idx) := by
  let s363 := s
  have h363 : Ready e a s363 363 := h
  have b363 : s363.mem.read = s.mem.read := rfl
  have hk := pub.done.1
  have read := frame pub small
  generalize st363 : step i363 s363 = s366
  obtain ⟨pc363,l363,df363,m363,d363,r363⟩ := exec363 h363.live st363.symm
  have p363 := single ha h363 i363 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st363.symm (xs:=[]) rfl
  have h366 : Ready e a s366 366 := h363.move pc363 l363 df363 m363 .rsi (by simp [sysvCalleeSaved])
    r363 (by rw [r363 _ (by decide)];exact h363.slot)
  have x363 : s366.regs.get .rsi = addr ((amount-UInt64.ofNat (ceilingAt m a idx)).toNat) := by rw [d363,grsi,gr10,lessWord more]
  have b366 : s366.mem.read = s.mem.read := by rw [m363]
  exact ⟨_,
    h366,
    p363,
    b366,
    (by rw [r363 .rdi (by decide), grdi]),
    (by rw [r363 .rdx (by decide), grdx]),
    (by rw [r363 .r8 (by decide), gr8]),
    (by rw [r363 .r9 (by decide), gr9]),
    (by rw [r363 .r11 (by decide), gr11]),
    x363,
    (by rw [r363 .rcx (by decide), grcx])⟩

end Lantern.Proofs.X86_64.GetValidatorsSweepWithdrawals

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

def directLog (e : Env) (_a : Args) : Log := [
    entry e 326 i326]

def directData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runDirect (ha : admitted e m a) (_he : Entry m a)
    (pub : Published m a s.mem.read ws next k) (small : ws.size ≤ limit a)
    {amount : UInt64}
    (h : Ready e a s 326)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (a.prior))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (idx))
    (gr11 : s.regs.get .r11 = addr ((named idx).toNat))
    (grsi : s.regs.get .rsi = addr (amount.toNat))
    (grcx : s.regs.get .rcx = addr (source a idx)) :
    ∃ t, Ready e a t 366 ∧
      Segment e s t (directLog e a) (directData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rdx = addr (a.prior) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (idx) ∧
      t.regs.get .r11 = addr ((named idx).toNat) ∧
      t.regs.get .rsi = addr (amount.toNat) ∧
      t.regs.get .rcx = addr (source a idx) := by
  let s326 := s
  have h326 : Ready e a s326 326 := h
  have b326 : s326.mem.read = s.mem.read := rfl
  have hk := pub.done.1
  have read := frame pub small
  obtain ⟨s328,h328,p326,m326,r326⟩ := back326 ha h326
  have b328 : s328.mem.read = s.mem.read := by rw [m326]
  exact ⟨_,
    h328,
    p326,
    b328,
    (by rw [r326, grdi]),
    (by rw [r326, grdx]),
    (by rw [r326, gr8]),
    (by rw [r326, gr9]),
    (by rw [r326, gr11]),
    (by rw [r326, grsi]),
    (by rw [r326, grcx])⟩

end Lantern.Proofs.X86_64.GetValidatorsSweepWithdrawals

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

def clipLog (e : Env) (_a : Args) : Log := [
    entry e 349 i349]

def clipData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runClip (ha : admitted e m a) (_he : Entry m a)
    (pub : Published m a s.mem.read ws next k) (small : ws.size ≤ limit a)
    {amount : UInt64}
    (h : Ready e a s 349)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (a.prior))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (pending a k))
    (gr11 : s.regs.get .r11 = addr (idx))
    (_grsi : s.regs.get .rsi = addr (amount.toNat))
    (grcx : s.regs.get .rcx = addr (source a idx))
    (grax : s.regs.get .rax = addr (requested m a k)) :
    ∃ t, Ready e a t 352 ∧
      Segment e s t (clipLog e a) (clipData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rdx = addr (a.prior) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (pending a k) ∧
      t.regs.get .r11 = addr (idx) ∧
      t.regs.get .rsi = addr (requested m a k) ∧
      t.regs.get .rcx = addr (source a idx) := by
  let s349 := s
  have h349 : Ready e a s349 349 := h
  have b349 : s349.mem.read = s.mem.read := rfl
  have hk := pub.done.1
  have read := frame pub small
  generalize st349 : step i349 s349 = s352
  obtain ⟨pc349,l349,df349,m349,d349,r349⟩ := exec349 h349.live st349.symm
  have p349 := single ha h349 i349 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st349.symm (xs:=[]) rfl
  have h352 : Ready e a s352 352 := h349.move pc349 l349 df349 m349 .rsi (by simp [sysvCalleeSaved])
    r349 (by rw [r349 _ (by decide)];exact h349.slot)
  have x349 : s352.regs.get .rsi = addr (requested m a k) := by rw [d349,grax]
  have b352 : s352.mem.read = s.mem.read := by rw [m349]
  exact ⟨_,
    h352,
    p349,
    b352,
    (by rw [r349 .rdi (by decide), grdi]),
    (by rw [r349 .rdx (by decide), grdx]),
    (by rw [r349 .r8 (by decide), gr8]),
    (by rw [r349 .r9 (by decide), gr9]),
    (by rw [r349 .r11 (by decide), gr11]),
    x349,
    (by rw [r349 .rcx (by decide), grcx])⟩

end Lantern.Proofs.X86_64.GetPendingPartialWithdrawals

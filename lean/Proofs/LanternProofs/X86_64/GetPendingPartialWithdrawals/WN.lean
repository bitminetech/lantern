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

def wnLog (e : Env) (_a : Args) : Log := [
    entry e 235 i235,
    entry e 239 i239,
    entry e 243 i243]

def wnData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runWN (ha : admitted e m a) (_he : Entry m a)
    (pub : Published m a s.mem.read ws next k) (small : ws.size ≤ limit a)
    (h : Ready e a s 235)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (a.prior))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (pending a k))
    (gr11 : s.regs.get .r11 = addr (idx))
    (grsi : s.regs.get .rsi = addr (sum.toNat))
    (grcx : s.regs.get .rcx = addr (dest a j))
    (gr10 : s.regs.get .r10 = addr (n+1)) :
    ∃ t, Ready e a t 208 ∧
      Segment e s t (wnLog e a) (wnData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rdx = addr (a.prior) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (pending a k) ∧
      t.regs.get .r11 = addr (idx) ∧
      t.regs.get .rsi = addr (sum.toNat) ∧
      t.regs.get .rcx = addr (dest a (j+1)) ∧
      t.regs.get .r10 = addr (n) := by
  let s235 := s
  have h235 : Ready e a s235 235 := h
  have b235 : s235.mem.read = s.mem.read := rfl
  have hk := pub.done.1
  have read := frame pub small
  generalize st235 : step i235 s235 = s239
  obtain ⟨pc235,l235,df235,m235,d235,r235⟩ := exec235 h235.live st235.symm
  have p235 := single ha h235 i235 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st235.symm (xs:=[]) rfl
  have h239 : Ready e a s239 239 := h235.move pc235 l235 df235 m235 .rcx (by simp [sysvCalleeSaved])
    r235 (by rw [r235 _ (by decide)];exact h235.slot)
  have x235 : s239.regs.get .rcx = addr (dest a (j+1)) := by rw [d235,grcx];exact newCursor a.out j
  have b239 : s239.mem.read = s.mem.read := by rw [m235]
  generalize st239 : step i239 s239 = s243
  obtain ⟨pc239,l239,df239,m239,d239,r239⟩ := exec239 h239.live st239.symm
  have p239 := single ha h239 i239 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st239.symm (xs:=[]) rfl
  have h243 : Ready e a s243 243 := h239.move pc239 l239 df239 m239 .r10 (by simp [sysvCalleeSaved])
    r239 (by rw [r239 _ (by decide)];exact h239.slot)
  have x239 : s243.regs.get .r10 = addr (n) := by rw [d239,r235 .r10 (by decide),gr10,AddBuilderToRegistry.decOne]
  have b243 : s243.mem.read = s.mem.read := by rw [m239];exact b239
  obtain ⟨s245,h245,p243,m243,r243⟩ := back243 ha h243
  have b245 : s245.mem.read = s.mem.read := by rw [m243];exact b243
  exact ⟨_,
    h245,
    ((p235.join p239).join p243),
    b245,
    (by rw [r243, r239 .rdi (by decide), r235 .rdi (by decide), grdi]),
    (by rw [r243, r239 .rdx (by decide), r235 .rdx (by decide), grdx]),
    (by rw [r243, r239 .r8 (by decide), r235 .r8 (by decide), gr8]),
    (by rw [r243, r239 .r9 (by decide), r235 .r9 (by decide), gr9]),
    (by rw [r243, r239 .r11 (by decide), r235 .r11 (by decide), gr11]),
    (by rw [r243, r239 .rsi (by decide), r235 .rsi (by decide), grsi]),
    (by rw [r243, r239 .rcx (by decide), x235]),
    (by rw [r243, x239])⟩

end Lantern.Proofs.X86_64.GetPendingPartialWithdrawals

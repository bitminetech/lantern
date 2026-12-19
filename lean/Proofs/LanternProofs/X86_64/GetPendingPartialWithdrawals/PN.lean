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

def pnLog (e : Env) (_a : Args) : Log := [
    entry e 191 i191,
    entry e 195 i195,
    entry e 199 i199]

def pnData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runPN (ha : admitted e m a) (_he : Entry m a)
    (pub : Published m a s.mem.read ws next k) (small : ws.size ≤ limit a)
    (h : Ready e a s 191)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (a.prior))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (pending a k))
    (gr11 : s.regs.get .r11 = addr (idx))
    (grsi : s.regs.get .rsi = addr (sum.toNat))
    (grcx : s.regs.get .rcx = addr (cursor a j))
    (gr10 : s.regs.get .r10 = addr (n+1)) :
    ∃ t, Ready e a t 164 ∧
      Segment e s t (pnLog e a) (pnData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rdx = addr (a.prior) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (pending a k) ∧
      t.regs.get .r11 = addr (idx) ∧
      t.regs.get .rsi = addr (sum.toNat) ∧
      t.regs.get .rcx = addr (cursor a (j+1)) ∧
      t.regs.get .r10 = addr (n) := by
  let s191 := s
  have h191 : Ready e a s191 191 := h
  have b191 : s191.mem.read = s.mem.read := rfl
  have hk := pub.done.1
  have read := frame pub small
  generalize st191 : step i191 s191 = s195
  obtain ⟨pc191,l191,df191,m191,d191,r191⟩ := exec191 h191.live st191.symm
  have p191 := single ha h191 i191 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st191.symm (xs:=[]) rfl
  have h195 : Ready e a s195 195 := h191.move pc191 l191 df191 m191 .rcx (by simp [sysvCalleeSaved])
    r191 (by rw [r191 _ (by decide)];exact h191.slot)
  have x191 : s195.regs.get .rcx = addr (cursor a (j+1)) := by rw [d191,grcx];exact newCursor a.prior j
  have b195 : s195.mem.read = s.mem.read := by rw [m191]
  generalize st195 : step i195 s195 = s199
  obtain ⟨pc195,l195,df195,m195,d195,r195⟩ := exec195 h195.live st195.symm
  have p195 := single ha h195 i195 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st195.symm (xs:=[]) rfl
  have h199 : Ready e a s199 199 := h195.move pc195 l195 df195 m195 .r10 (by simp [sysvCalleeSaved])
    r195 (by rw [r195 _ (by decide)];exact h195.slot)
  have x195 : s199.regs.get .r10 = addr (n) := by rw [d195,r191 .r10 (by decide),gr10,AddBuilderToRegistry.decOne]
  have b199 : s199.mem.read = s.mem.read := by rw [m195];exact b195
  obtain ⟨s201,h201,p199,m199,r199⟩ := back199 ha h199
  have b201 : s201.mem.read = s.mem.read := by rw [m199];exact b199
  exact ⟨_,
    h201,
    ((p191.join p195).join p199),
    b201,
    (by rw [r199, r195 .rdi (by decide), r191 .rdi (by decide), grdi]),
    (by rw [r199, r195 .rdx (by decide), r191 .rdx (by decide), grdx]),
    (by rw [r199, r195 .r8 (by decide), r191 .r8 (by decide), gr8]),
    (by rw [r199, r195 .r9 (by decide), r191 .r9 (by decide), gr9]),
    (by rw [r199, r195 .r11 (by decide), r191 .r11 (by decide), gr11]),
    (by rw [r199, r195 .rsi (by decide), r191 .rsi (by decide), grsi]),
    (by rw [r199, r195 .rcx (by decide), x191]),
    (by rw [r199, x195])⟩

end Lantern.Proofs.X86_64.GetPendingPartialWithdrawals

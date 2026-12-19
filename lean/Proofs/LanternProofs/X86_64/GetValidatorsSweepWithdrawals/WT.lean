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

def wtLog (e : Env) (_a : Args) : Log := [
    entry e 192 i192,
    entry e 195 i195]

def wtData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runWT (ha : admitted e m a) (_he : Entry m a)
    (pub : Published m a s.mem.read ws next k) (small : ws.size ≤ limit a)
    (hn : n < 2^64)
    (h : Ready e a s 192)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (a.prior))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (idx))
    (gr11 : s.regs.get .r11 = addr ((named idx).toNat))
    (grsi : s.regs.get .rsi = addr (sum.toNat))
    (grcx : s.regs.get .rcx = addr (dest a j))
    (gr10 : s.regs.get .r10 = addr (n)) :
    ∃ t, Ready e a t (if n = 0 then 229 else 197) ∧
      Segment e s t (wtLog e a) (wtData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rdx = addr (a.prior) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (idx) ∧
      t.regs.get .r11 = addr ((named idx).toNat) ∧
      t.regs.get .rsi = addr (sum.toNat) ∧
      t.regs.get .rcx = addr (dest a j) ∧
      t.regs.get .r10 = addr (n) := by
  let s192 := s
  have h192 : Ready e a s192 192 := h
  have b192 : s192.mem.read = s.mem.read := rfl
  have hk := pub.done.1
  have read := frame pub small
  generalize st192 : step i192 s192 = s195
  obtain ⟨pc192,l192,df192,m192,zf192,r192⟩ := exec192 h192.live st192.symm
  have p192 := single ha h192 i192 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st192.symm (xs:=[]) rfl
  have h195 : Ready e a s195 195 := h192.store pc192 l192 df192 r192 (by unfold Frame;rw [m192];exact h192.frame) rfl
  have b195 : s195.mem.read = s.mem.read := by rw [m192]
  obtain ⟨s197,h197,p195,m195,r195⟩ := branch195 ha h195 (n = 0) (by
      simp only [Cc.eval,zf192,beq_iff_eq];rw [gr10];exact addrZero hn)
  have b197 : s197.mem.read = s.mem.read := by rw [m195];exact b195
  exact ⟨_,
    h197,
    (p192.join p195),
    b197,
    (by rw [r195, r192, grdi]),
    (by rw [r195, r192, grdx]),
    (by rw [r195, r192, gr8]),
    (by rw [r195, r192, gr9]),
    (by rw [r195, r192, gr11]),
    (by rw [r195, r192, grsi]),
    (by rw [r195, r192, grcx]),
    (by rw [r195, r192, gr10])⟩

end Lantern.Proofs.X86_64.GetValidatorsSweepWithdrawals

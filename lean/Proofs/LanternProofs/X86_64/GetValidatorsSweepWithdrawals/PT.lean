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

def ptLog (e : Env) (_a : Args) : Log := [
    entry e 148 i148,
    entry e 151 i151]

def ptData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runPT (ha : admitted e m a) (_he : Entry m a)
    (pub : Published m a s.mem.read ws next k) (small : ws.size ≤ limit a)
    (hn : n < 2^64)
    (h : Ready e a s 148)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (a.prior))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (idx))
    (gr11 : s.regs.get .r11 = addr ((named idx).toNat))
    (grsi : s.regs.get .rsi = addr (sum.toNat))
    (grcx : s.regs.get .rcx = addr (cursor a j))
    (gr10 : s.regs.get .r10 = addr (n)) :
    ∃ t, Ready e a t (if n = 0 then 185 else 153) ∧
      Segment e s t (ptLog e a) (ptData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rdx = addr (a.prior) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (idx) ∧
      t.regs.get .r11 = addr ((named idx).toNat) ∧
      t.regs.get .rsi = addr (sum.toNat) ∧
      t.regs.get .rcx = addr (cursor a j) ∧
      t.regs.get .r10 = addr (n) := by
  let s148 := s
  have h148 : Ready e a s148 148 := h
  have b148 : s148.mem.read = s.mem.read := rfl
  have hk := pub.done.1
  have read := frame pub small
  generalize st148 : step i148 s148 = s151
  obtain ⟨pc148,l148,df148,m148,zf148,r148⟩ := exec148 h148.live st148.symm
  have p148 := single ha h148 i148 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st148.symm (xs:=[]) rfl
  have h151 : Ready e a s151 151 := h148.store pc148 l148 df148 r148 (by unfold Frame;rw [m148];exact h148.frame) rfl
  have b151 : s151.mem.read = s.mem.read := by rw [m148]
  obtain ⟨s153,h153,p151,m151,r151⟩ := branch151 ha h151 (n = 0) (by
      simp only [Cc.eval,zf148,beq_iff_eq];rw [gr10];exact addrZero hn)
  have b153 : s153.mem.read = s.mem.read := by rw [m151];exact b151
  exact ⟨_,
    h153,
    (p148.join p151),
    b153,
    (by rw [r151, r148, grdi]),
    (by rw [r151, r148, grdx]),
    (by rw [r151, r148, gr8]),
    (by rw [r151, r148, gr9]),
    (by rw [r151, r148, gr11]),
    (by rw [r151, r148, grsi]),
    (by rw [r151, r148, grcx]),
    (by rw [r151, r148, gr10])⟩

end Lantern.Proofs.X86_64.GetValidatorsSweepWithdrawals

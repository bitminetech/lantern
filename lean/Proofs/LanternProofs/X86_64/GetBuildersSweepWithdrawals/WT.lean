import LanternProofs.BuilderSweepArithmetic
import LanternProofs.GetBuildersSweepWithdrawals
import LanternProofs.X86_64.GetBuildersSweepWithdrawals.Flags

namespace Lantern.Proofs.X86_64.GetBuildersSweepWithdrawals

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetBuildersSweepWithdrawals
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.GetBuildersSweepWithdrawals
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Reference.GetBuilderWithdrawals (listBytes maxCount)
open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero)
open Lantern.Reference.GetIndexForNewBuilder (buildersOffset u64At_lt)
open EthLib.Consensus (Withdrawal)
variable {ws : Array Withdrawal} {next : UInt64} {sum : UInt64} {j : Nat}

def wtLog (e : Env) (_a : Args) : Log := [
    entry e 202 i202,
    entry e 205 i205]

def wtData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runWT (ha : admitted e m a) (_he : Entry m a)
    (pub : Published m a s.mem.read ws next k) (small : ws.size ≤ limit a)
    (hn : n < 2^64)
    (h : Ready e a s 202)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (a.prior))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (idx))
    (gr11 : s.regs.get .r11 = addr ((named idx).toNat))
    (grsi : s.regs.get .rsi = addr (sum.toNat))
    (grcx : s.regs.get .rcx = addr (dest a j))
    (gr10 : s.regs.get .r10 = addr (n)) :
    ∃ t, Ready e a t (if n = 0 then 239 else 207) ∧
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
  let s202 := s
  have h202 : Ready e a s202 202 := h
  have b202 : s202.mem.read = s.mem.read := rfl
  have hk := pub.done.1
  have read := frame pub small
  generalize st202 : step i202 s202 = s205
  obtain ⟨pc202,l202,df202,m202,zf202,r202⟩ := exec202 h202.live st202.symm
  have p202 := single ha h202 i202 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st202.symm (xs:=[]) rfl
  have h205 : Ready e a s205 205 := h202.store pc202 l202 df202 r202 (by unfold Frame;rw [m202];exact h202.frame) rfl
  have b205 : s205.mem.read = s.mem.read := by rw [m202]
  obtain ⟨s207,h207,p205,m205,r205⟩ := branch205 ha h205 (n = 0) (by
      simp only [Cc.eval,zf202,beq_iff_eq];rw [gr10];exact addrZero hn)
  have b207 : s207.mem.read = s.mem.read := by rw [m205];exact b205
  exact ⟨_,
    h207,
    (p202.join p205),
    b207,
    (by rw [r205, r202, grdi]),
    (by rw [r205, r202, grdx]),
    (by rw [r205, r202, gr8]),
    (by rw [r205, r202, gr9]),
    (by rw [r205, r202, gr11]),
    (by rw [r205, r202, grsi]),
    (by rw [r205, r202, grcx]),
    (by rw [r205, r202, gr10])⟩

end Lantern.Proofs.X86_64.GetBuildersSweepWithdrawals

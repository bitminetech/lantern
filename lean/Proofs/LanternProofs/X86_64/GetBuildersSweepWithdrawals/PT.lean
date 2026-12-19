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

def ptLog (e : Env) (_a : Args) : Log := [
    entry e 158 i158,
    entry e 161 i161]

def ptData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runPT (ha : admitted e m a) (_he : Entry m a)
    (pub : Published m a s.mem.read ws next k) (small : ws.size ≤ limit a)
    (hn : n < 2^64)
    (h : Ready e a s 158)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (a.prior))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (idx))
    (gr11 : s.regs.get .r11 = addr ((named idx).toNat))
    (grsi : s.regs.get .rsi = addr (sum.toNat))
    (grcx : s.regs.get .rcx = addr (cursor a j))
    (gr10 : s.regs.get .r10 = addr (n)) :
    ∃ t, Ready e a t (if n = 0 then 195 else 163) ∧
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
  let s158 := s
  have h158 : Ready e a s158 158 := h
  have b158 : s158.mem.read = s.mem.read := rfl
  have hk := pub.done.1
  have read := frame pub small
  generalize st158 : step i158 s158 = s161
  obtain ⟨pc158,l158,df158,m158,zf158,r158⟩ := exec158 h158.live st158.symm
  have p158 := single ha h158 i158 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st158.symm (xs:=[]) rfl
  have h161 : Ready e a s161 161 := h158.store pc158 l158 df158 r158 (by unfold Frame;rw [m158];exact h158.frame) rfl
  have b161 : s161.mem.read = s.mem.read := by rw [m158]
  obtain ⟨s163,h163,p161,m161,r161⟩ := branch161 ha h161 (n = 0) (by
      simp only [Cc.eval,zf158,beq_iff_eq];rw [gr10];exact addrZero hn)
  have b163 : s163.mem.read = s.mem.read := by rw [m161];exact b161
  exact ⟨_,
    h163,
    (p158.join p161),
    b163,
    (by rw [r161, r158, grdi]),
    (by rw [r161, r158, grdx]),
    (by rw [r161, r158, gr8]),
    (by rw [r161, r158, gr9]),
    (by rw [r161, r158, gr11]),
    (by rw [r161, r158, grsi]),
    (by rw [r161, r158, grcx]),
    (by rw [r161, r158, gr10])⟩

end Lantern.Proofs.X86_64.GetBuildersSweepWithdrawals

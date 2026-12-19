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

def wrapLog (e : Env) (_a : Args) : Log := [
    entry e 390 i390]

def wrapData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runWrap (ha : admitted e m a) (_he : Entry m a)
    (pub : Published m a s.mem.read ws next k) (small : ws.size ≤ limit a)
    (h : Ready e a s 390)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (a.prior))
    (gr8 : s.regs.get .r8 = addr (a.out)) :
    ∃ t, Ready e a t 393 ∧
      Segment e s t (wrapLog e a) (wrapData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rdx = addr (a.prior) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (0) := by
  let s390 := s
  have h390 : Ready e a s390 390 := h
  have b390 : s390.mem.read = s.mem.read := rfl
  have hk := pub.done.1
  have read := frame pub small
  generalize st390 : step i390 s390 = s393
  obtain ⟨pc390,l390,df390,m390,d390,r390⟩ := exec390 h390.live st390.symm
  have p390 := single ha h390 i390 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st390.symm (xs:=[]) rfl
  have h393 : Ready e a s393 393 := h390.move pc390 l390 df390 m390 .r9 (by simp [sysvCalleeSaved])
    r390 (by rw [r390 _ (by decide)];exact h390.slot)
  have x390 : s393.regs.get .r9 = addr (0) := by exact d390
  have b393 : s393.mem.read = s.mem.read := by rw [m390]
  exact ⟨_,
    h393,
    p390,
    b393,
    (by rw [r390 .rdi (by decide), grdi]),
    (by rw [r390 .rdx (by decide), grdx]),
    (by rw [r390 .r8 (by decide), gr8]),
    x390⟩

end Lantern.Proofs.X86_64.GetBuildersSweepWithdrawals

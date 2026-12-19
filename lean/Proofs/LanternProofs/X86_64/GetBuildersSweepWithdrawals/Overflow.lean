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

def overflowLog (e : Env) (_a : Args) : Log := [
    entry e 431 i431]

def overflowData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runOverflow (ha : admitted e m a)
    (h : Ready e a s 431) :
    ∃ t, Ready e a t 436 ∧
      Segment e s t (overflowLog e a) (overflowData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rax = addr (4) := by
  let s431 := s
  have h431 : Ready e a s431 431 := h
  have b431 : s431.mem.read = s.mem.read := rfl
  generalize st431 : step i431 s431 = s436
  obtain ⟨pc431,l431,df431,m431,d431,r431⟩ := exec431 h431.live st431.symm
  have p431 := single ha h431 i431 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st431.symm (xs:=[]) rfl
  have h436 : Ready e a s436 436 := h431.move pc431 l431 df431 m431 .rax (by simp [sysvCalleeSaved])
    r431 (by rw [r431 _ (by decide)];exact h431.slot)
  have x431 : s436.regs.get .rax = addr (4) := by exact d431
  have b436 : s436.mem.read = s.mem.read := by rw [m431]
  exact ⟨_,
    h436,
    p431,
    b436,
    x431⟩

end Lantern.Proofs.X86_64.GetBuildersSweepWithdrawals

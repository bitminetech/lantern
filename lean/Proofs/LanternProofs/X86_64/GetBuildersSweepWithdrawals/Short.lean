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

def shortLog (e : Env) (_a : Args) : Log := [
    entry e 413 i413]

def shortData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runShort (ha : admitted e m a)
    (h : Ready e a s 413) :
    ∃ t, Ready e a t 418 ∧
      Segment e s t (shortLog e a) (shortData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rax = addr (1) := by
  let s413 := s
  have h413 : Ready e a s413 413 := h
  have b413 : s413.mem.read = s.mem.read := rfl
  generalize st413 : step i413 s413 = s418
  obtain ⟨pc413,l413,df413,m413,d413,r413⟩ := exec413 h413.live st413.symm
  have p413 := single ha h413 i413 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st413.symm (xs:=[]) rfl
  have h418 : Ready e a s418 418 := h413.move pc413 l413 df413 m413 .rax (by simp [sysvCalleeSaved])
    r413 (by rw [r413 _ (by decide)];exact h413.slot)
  have x413 : s418.regs.get .rax = addr (1) := by exact d413
  have b418 : s418.mem.read = s.mem.read := by rw [m413]
  exact ⟨_,
    h418,
    p413,
    b418,
    x413⟩

end Lantern.Proofs.X86_64.GetBuildersSweepWithdrawals

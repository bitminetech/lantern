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

def doneLog (e : Env) (_a : Args) : Log := [
    entry e 410 i410]

def doneData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runDone (ha : admitted e m a)
    (h : Ready e a s 410) :
    ∃ t, Ready e a t 412 ∧
      Segment e s t (doneLog e a) (doneData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rax = addr (0) := by
  let s410 := s
  have h410 : Ready e a s410 410 := h
  have b410 : s410.mem.read = s.mem.read := rfl
  generalize st410 : step i410 s410 = s412
  obtain ⟨pc410,l410,df410,m410,d410,r410⟩ := exec410 h410.live st410.symm
  have p410 := single ha h410 i410 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st410.symm (xs:=[]) rfl
  have h412 : Ready e a s412 412 := h410.move pc410 l410 df410 m410 .rax (by simp [sysvCalleeSaved])
    r410 (by rw [r410 _ (by decide)];exact h410.slot)
  have x410 : s412.regs.get .rax = addr (0) := by exact d410
  have b412 : s412.mem.read = s.mem.read := by rw [m410]
  exact ⟨_,
    h412,
    p410,
    b412,
    x410⟩

end Lantern.Proofs.X86_64.GetBuildersSweepWithdrawals

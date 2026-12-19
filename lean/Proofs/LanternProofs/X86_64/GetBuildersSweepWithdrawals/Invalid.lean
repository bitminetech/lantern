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

def invalidLog (e : Env) (_a : Args) : Log := [
    entry e 419 i419]

def invalidData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runInvalid (ha : admitted e m a)
    (h : Ready e a s 419) :
    ∃ t, Ready e a t 424 ∧
      Segment e s t (invalidLog e a) (invalidData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rax = addr (13) := by
  let s419 := s
  have h419 : Ready e a s419 419 := h
  have b419 : s419.mem.read = s.mem.read := rfl
  generalize st419 : step i419 s419 = s424
  obtain ⟨pc419,l419,df419,m419,d419,r419⟩ := exec419 h419.live st419.symm
  have p419 := single ha h419 i419 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st419.symm (xs:=[]) rfl
  have h424 : Ready e a s424 424 := h419.move pc419 l419 df419 m419 .rax (by simp [sysvCalleeSaved])
    r419 (by rw [r419 _ (by decide)];exact h419.slot)
  have x419 : s424.regs.get .rax = addr (13) := by exact d419
  have b424 : s424.mem.read = s.mem.read := by rw [m419]
  exact ⟨_,
    h424,
    p419,
    b424,
    x419⟩

end Lantern.Proofs.X86_64.GetBuildersSweepWithdrawals

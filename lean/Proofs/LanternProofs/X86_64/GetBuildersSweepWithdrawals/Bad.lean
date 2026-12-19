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

def badLog (e : Env) (_a : Args) : Log := [
    entry e 425 i425]

def badData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runBad (ha : admitted e m a)
    (h : Ready e a s 425) :
    ∃ t, Ready e a t 430 ∧
      Segment e s t (badLog e a) (badData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rax = addr (31) := by
  let s425 := s
  have h425 : Ready e a s425 425 := h
  have b425 : s425.mem.read = s.mem.read := rfl
  generalize st425 : step i425 s425 = s430
  obtain ⟨pc425,l425,df425,m425,d425,r425⟩ := exec425 h425.live st425.symm
  have p425 := single ha h425 i425 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st425.symm (xs:=[]) rfl
  have h430 : Ready e a s430 430 := h425.move pc425 l425 df425 m425 .rax (by simp [sysvCalleeSaved])
    r425 (by rw [r425 _ (by decide)];exact h425.slot)
  have x425 : s430.regs.get .rax = addr (31) := by exact d425
  have b430 : s430.mem.read = s.mem.read := by rw [m425]
  exact ⟨_,
    h430,
    p425,
    b430,
    x425⟩

end Lantern.Proofs.X86_64.GetBuildersSweepWithdrawals

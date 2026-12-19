import LanternProofs.GetBuilderWithdrawals
import LanternProofs.X86_64.GetBuilderWithdrawals.Branches

namespace Lantern.Proofs.X86_64.GetBuilderWithdrawals

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetBuilderWithdrawals
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.GetBuilderWithdrawals
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}

def overflowLog (e : Env) (_a : Args) : Log := [
    entry e 191 i191]

def overflowData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runOverflow (ha : admitted e m a)
    (h : Ready e a s 191) (orig : s.mem.read = m) :
    ∃ t, Ready e a t 196 ∧
      Segment e s t (overflowLog e a) (overflowData e a) ∧
      t.mem.read = m ∧
      t.regs.get .rax = addr (4) := by
  let s191 := s
  have h191 : Ready e a s191 191 := h
  have b191 : s191.mem.read = m := orig
  generalize st191 : step i191 s191 = s196
  obtain ⟨pc191,l191,df191,m191,d191,r191⟩ := exec191 h191.live st191.symm
  have p191 := single ha h191 i191 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st191.symm (xs:=[]) rfl
  have h196 : Ready e a s196 196 := h191.move pc191 l191 df191 m191 .rax (by simp [sysvCalleeSaved])
    r191 (by rw [r191 _ (by decide)];exact h191.slot)
  have x191 : s196.regs.get .rax = addr (4) := by exact d191
  have b196 : s196.mem.read = m := by rw [m191];exact b191
  exact ⟨_,
    h196,
    p191,
    b196,
    x191⟩

end Lantern.Proofs.X86_64.GetBuilderWithdrawals

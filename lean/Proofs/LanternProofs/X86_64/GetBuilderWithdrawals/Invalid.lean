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

def invalidLog (e : Env) (_a : Args) : Log := [
    entry e 185 i185]

def invalidData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runInvalid (ha : admitted e m a)
    (h : Ready e a s 185) (orig : s.mem.read = m) :
    ∃ t, Ready e a t 190 ∧
      Segment e s t (invalidLog e a) (invalidData e a) ∧
      t.mem.read = m ∧
      t.regs.get .rax = addr (13) := by
  let s185 := s
  have h185 : Ready e a s185 185 := h
  have b185 : s185.mem.read = m := orig
  generalize st185 : step i185 s185 = s190
  obtain ⟨pc185,l185,df185,m185,d185,r185⟩ := exec185 h185.live st185.symm
  have p185 := single ha h185 i185 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st185.symm (xs:=[]) rfl
  have h190 : Ready e a s190 190 := h185.move pc185 l185 df185 m185 .rax (by simp [sysvCalleeSaved])
    r185 (by rw [r185 _ (by decide)];exact h185.slot)
  have x185 : s190.regs.get .rax = addr (13) := by exact d185
  have b190 : s190.mem.read = m := by rw [m185];exact b185
  exact ⟨_,
    h190,
    p185,
    b190,
    x185⟩

end Lantern.Proofs.X86_64.GetBuilderWithdrawals

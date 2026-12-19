import LanternProofs.ParticipationMatching
import LanternProofs.GetUnslashedParticipatingIndices
import LanternProofs.X86_64.GetUnslashedParticipatingIndices.Branches

namespace Lantern.Proofs.X86_64.GetUnslashedParticipatingIndices

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetUnslashedParticipatingIndices
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.GetUnslashedParticipatingIndices
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {j : Nat}

def invalidLog (e : Env) (_a : Args) : Log := [
    entry e 219 i219]

def invalidData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runInvalid (ha : admitted e m a)
    (h : Ready e a s 219) :
    ∃ t, Ready e a t 224 ∧
      Segment e s t (invalidLog e a) (invalidData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rax = addr (3) := by
  let s219 := s
  have h219 : Ready e a s219 219 := h
  have b219 : s219.mem.read = s.mem.read := rfl
  generalize st219 : step i219 s219 = s224
  obtain ⟨pc219,l219,df219,m219,d219,r219⟩ := exec219 h219.live st219.symm
  have p219 := single ha h219 i219 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st219.symm (xs:=[]) rfl
  have h224 : Ready e a s224 224 := h219.move pc219 l219 df219 m219 .rax (by simp [sysvCalleeSaved])
    r219 (by rw [r219 _ (by decide)];exact h219.slot)
  have x219 : s224.regs.get .rax = addr (3) := by exact d219
  have b224 : s224.mem.read = s.mem.read := by rw [m219]
  exact ⟨_,
    h224,
    p219,
    b224,
    x219⟩

end Lantern.Proofs.X86_64.GetUnslashedParticipatingIndices

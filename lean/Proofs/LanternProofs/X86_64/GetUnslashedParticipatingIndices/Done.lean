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

def doneLog (e : Env) (_a : Args) : Log := [
    entry e 210 i210]

def doneData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runDone (ha : admitted e m a)
    (h : Ready e a s 210) :
    ∃ t, Ready e a t 212 ∧
      Segment e s t (doneLog e a) (doneData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rax = addr (0) := by
  let s210 := s
  have h210 : Ready e a s210 210 := h
  have b210 : s210.mem.read = s.mem.read := rfl
  generalize st210 : step i210 s210 = s212
  obtain ⟨pc210,l210,df210,m210,d210,r210⟩ := exec210 h210.live st210.symm
  have p210 := single ha h210 i210 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st210.symm (xs:=[]) rfl
  have h212 : Ready e a s212 212 := h210.move pc210 l210 df210 m210 .rax (by simp [sysvCalleeSaved])
    r210 (by rw [r210 _ (by decide)];exact h210.slot)
  have x210 : s212.regs.get .rax = addr (0) := by exact d210
  have b212 : s212.mem.read = s.mem.read := by rw [m210]
  exact ⟨_,
    h212,
    p210,
    b212,
    x210⟩

end Lantern.Proofs.X86_64.GetUnslashedParticipatingIndices

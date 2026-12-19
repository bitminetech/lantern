import LanternProofs.AddBuilderScan
import LanternProofs.AddBuilderToRegistry
import LanternProofs.X86_64.AddBuilderToRegistry.Branches

namespace Lantern.Proofs.X86_64.AddBuilderToRegistry

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.AddBuilderToRegistry
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.AddBuilderToRegistry
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}

def failLog (e : Env) (_a : Args) : Log := [
    entry e 364 i364]

def failData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runFail (ha : admitted e m a)
    (h : Ready e a s 364) (orig : s.mem.read = m) :
    ∃ t, Ready e a t 369 ∧
      Segment e s t (failLog e a) (failData e a) ∧
      t.mem.read = m ∧
      t.regs.get .rax = addr (1) := by
  let s364 := s
  have h364 : Ready e a s364 364 := h
  have b364 : s364.mem.read = m := orig
  generalize st364 : step i364 s364 = s369
  obtain ⟨pc364,l364,df364,m364,d364,r364⟩ := exec364 h364.live st364.symm
  have p364 := single ha h364 i364 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st364.symm (xs:=[]) rfl
  have h369 : Ready e a s369 369 := h364.move pc364 l364 df364 m364 .rax (by simp [sysvCalleeSaved])
    r364 (by rw [r364 _ (by decide)];exact h364.slot)
  have x364 : s369.regs.get .rax = addr (1) := by exact d364
  have b369 : s369.mem.read = m := by rw [m364];exact b364
  exact ⟨_,
    h369,
    p364,
    b369,
    x364⟩

end Lantern.Proofs.X86_64.AddBuilderToRegistry

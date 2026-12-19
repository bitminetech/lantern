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

def beginscanLog (e : Env) (_a : Args) : Log := [
    entry e 120 i120,
    entry e 123 i123]

def beginscanData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runBeginScan (ha : admitted e m a) (_he : Entry m a)
    (h : Ready e a s 120)
    (grdi : s.regs.get .rdi = addr (source a 0))
    (grsi : s.regs.get .rsi = addr (atFlag a 0))
    (grdx : s.regs.get .rdx = addr (a.epoch))
    (grcx : s.regs.get .rcx = addr (a.bit))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (a.validators)) :
    ∃ t, Ready e a t 126 ∧
      Segment e s t (beginscanLog e a) (beginscanData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (source a 0) ∧
      t.regs.get .rsi = addr (atFlag a 0) ∧
      t.regs.get .rdx = addr (a.epoch) ∧
      t.regs.get .rcx = addr (a.bit) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (a.validators) ∧
      t.regs.get .r10 = addr (0) ∧
      t.regs.get .r11 = addr (0) := by
  let s120 := s
  have h120 : Ready e a s120 120 := h
  have b120 : s120.mem.read = s.mem.read := rfl
  generalize st120 : step i120 s120 = s123
  obtain ⟨pc120,l120,df120,m120,d120,r120⟩ := exec120 h120.live st120.symm
  have p120 := single ha h120 i120 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st120.symm (xs:=[]) rfl
  have h123 : Ready e a s123 123 := h120.move pc120 l120 df120 m120 .r10 (by simp [sysvCalleeSaved])
    r120 (by rw [r120 _ (by decide)];exact h120.slot)
  have x120 : s123.regs.get .r10 = addr (0) := by exact d120
  have b123 : s123.mem.read = s.mem.read := by rw [m120]
  generalize st123 : step i123 s123 = s126
  obtain ⟨pc123,l123,df123,m123,d123,r123⟩ := exec123 h123.live st123.symm
  have p123 := single ha h123 i123 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st123.symm (xs:=[]) rfl
  have h126 : Ready e a s126 126 := h123.move pc123 l123 df123 m123 .r11 (by simp [sysvCalleeSaved])
    r123 (by rw [r123 _ (by decide)];exact h123.slot)
  have x123 : s126.regs.get .r11 = addr (0) := by exact d123
  have b126 : s126.mem.read = s.mem.read := by rw [m123];exact b123
  exact ⟨_,
    h126,
    (p120.join p123),
    b126,
    (by rw [r123 .rdi (by decide), r120 .rdi (by decide), grdi]),
    (by rw [r123 .rsi (by decide), r120 .rsi (by decide), grsi]),
    (by rw [r123 .rdx (by decide), r120 .rdx (by decide), grdx]),
    (by rw [r123 .rcx (by decide), r120 .rcx (by decide), grcx]),
    (by rw [r123 .r8 (by decide), r120 .r8 (by decide), gr8]),
    (by rw [r123 .r9 (by decide), r120 .r9 (by decide), gr9]),
    (by rw [r123 .r10 (by decide), x120]),
    x123⟩

end Lantern.Proofs.X86_64.GetUnslashedParticipatingIndices

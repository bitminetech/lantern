import LanternProofs.JustificationSpans
import LanternProofs.X86_64.WeighJustificationAndFinalization.CpuLemmas

namespace Lantern.Proofs.X86_64.WeighJustificationAndFinalization

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.WeighJustificationAndFinalization
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.WeighJustificationAndFinalization
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {src : Nat}

def markcurrentLog (e : Env) (_a : Args) : Log := [
    entry e 187 i187,
    entry e 191 i191]

def markcurrentData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runMarkCurrent (ha : admitted e m a) (_he : Entry m a)
    (h : Ready e a s 187)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (current a))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (current a))
    (gr10 : s.regs.get .r10 = addr (before a))
    (gr11 : s.regs.get .r11 = addr (header a)) :
    ∃ t, Ready e a t 195 ∧
      Segment e s t (markcurrentLog e a) (markcurrentData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rdx = addr (current a+1) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (current a) ∧
      t.regs.get .r10 = addr (before a ||| 1) ∧
      t.regs.get .r11 = addr (header a) := by
  let s187 := s
  have h187 : Ready e a s187 187 := h
  have b187 : s187.mem.read = s.mem.read := rfl
  generalize st187 : step i187 s187 = s191
  obtain ⟨pc187,l187,df187,m187,cf187,d187,r187⟩ := exec187 h187.live st187.symm
  have p187 := single ha h187 i187 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st187.symm (xs:=[]) rfl
  have h191 : Ready e a s191 191 := h187.move pc187 l187 df187 m187 .rdx (by simp [sysvCalleeSaved])
    r187 (by rw [r187 _ (by decide)];exact h187.slot)
  have x187 : s191.regs.get .rdx = addr (current a+1) := by rw [d187,grdx];exact plusAddr (current a) (1) (current a+1) (by rfl)
  have b191 : s191.mem.read = s.mem.read := by rw [m187]
  generalize st191 : step i191 s191 = s195
  obtain ⟨pc191,l191,df191,m191,d191,r191⟩ := exec191 h191.live st191.symm
  have p191 := single ha h191 i191 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st191.symm (xs:=[]) rfl
  have h195 : Ready e a s195 195 := h191.move pc191 l191 df191 m191 .r10 (by simp [sysvCalleeSaved])
    r191 (by rw [r191 _ (by decide)];exact h191.slot)
  have x191 : s195.regs.get .r10 = addr (before a ||| 1) := by rw [d191,r187 .r10 (by decide),gr10];exact orAddr (before a) 1
  have b195 : s195.mem.read = s.mem.read := by rw [m191];exact b191
  exact ⟨_,
    h195,
    (p187.join p191),
    b195,
    (by rw [r191 .rdi (by decide), r187 .rdi (by decide), grdi]),
    (by rw [r191 .rdx (by decide), x187]),
    (by rw [r191 .r8 (by decide), r187 .r8 (by decide), gr8]),
    (by rw [r191 .r9 (by decide), r187 .r9 (by decide), gr9]),
    x191,
    (by rw [r191 .r11 (by decide), r187 .r11 (by decide), gr11])⟩

end Lantern.Proofs.X86_64.WeighJustificationAndFinalization

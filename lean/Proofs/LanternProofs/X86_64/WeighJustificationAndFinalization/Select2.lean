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

def select2Log (e : Env) (_a : Args) : Log := [
    entry e 312 i312,
    entry e 315 i315]

def select2Data (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runSelect2 (ha : admitted e m a) (_he : Entry m a)
    (h : Ready e a s 312)
    (grdi : s.regs.get .rdi = addr (a.state))
    (_grsi : s.regs.get .rsi = addr (src))
    (grdx : s.regs.get .rdx = addr (pick a))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (current a))
    (gr10 : s.regs.get .r10 = addr (bits a))
    (gr11 : s.regs.get .r11 = addr (header a)) :
    ∃ t, Ready e a t 319 ∧
      Segment e s t (select2Log e a) (select2Data e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr (cell a 6) ∧
      t.regs.get .rdx = addr (pick a) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (current a) ∧
      t.regs.get .r10 = addr (bits a) ∧
      t.regs.get .r11 = addr (header a) := by
  let s312 := s
  have h312 : Ready e a s312 312 := h
  have b312 : s312.mem.read = s.mem.read := rfl
  generalize st312 : step i312 s312 = s315
  obtain ⟨pc312,l312,df312,m312,d312,r312⟩ := exec312 h312.live st312.symm
  have p312 := single ha h312 i312 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st312.symm (xs:=[]) rfl
  have h315 : Ready e a s315 315 := h312.move pc312 l312 df312 m312 .rsi (by simp [sysvCalleeSaved])
    r312 (by rw [r312 _ (by decide)];exact h312.slot)
  have x312 : s315.regs.get .rsi = addr (header a) := by rw [d312,gr11]
  have b315 : s315.mem.read = s.mem.read := by rw [m312]
  generalize st315 : step i315 s315 = s319
  obtain ⟨pc315,l315,df315,m315,cf315,d315,r315⟩ := exec315 h315.live st315.symm
  have p315 := single ha h315 i315 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st315.symm (xs:=[]) rfl
  have h319 : Ready e a s319 319 := h315.move pc315 l315 df315 m315 .rsi (by simp [sysvCalleeSaved])
    r315 (by rw [r315 _ (by decide)];exact h315.slot)
  have x315 : s319.regs.get .rsi = addr (cell a 6) := by rw [d315,x312];exact plusAddr (header a) (48) (cell a 6) (by rfl)
  have b319 : s319.mem.read = s.mem.read := by rw [m315];exact b315
  exact ⟨_,
    h319,
    (p312.join p315),
    b319,
    (by rw [r315 .rdi (by decide), r312 .rdi (by decide), grdi]),
    x315,
    (by rw [r315 .rdx (by decide), r312 .rdx (by decide), grdx]),
    (by rw [r315 .r8 (by decide), r312 .r8 (by decide), gr8]),
    (by rw [r315 .r9 (by decide), r312 .r9 (by decide), gr9]),
    (by rw [r315 .r10 (by decide), r312 .r10 (by decide), gr10]),
    (by rw [r315 .r11 (by decide), r312 .r11 (by decide), gr11])⟩

end Lantern.Proofs.X86_64.WeighJustificationAndFinalization

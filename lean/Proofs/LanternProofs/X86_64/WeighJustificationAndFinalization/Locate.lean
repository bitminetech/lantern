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

def locateLog (e : Env) (a : Args) : Log := [
    entry e 460 (i460 a.preset),
    entry e 464 (i464 a.preset),
    entry e 471 i471,
    entry e 475 i475]

def locateData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runLocate (ha : admitted e m a) (_he : Entry m a)
    (h : Ready e a s 460)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (chosen a))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr11 : s.regs.get .r11 = addr (header a)) :
    ∃ t, Ready e a t 478 ∧
      Segment e s t (locateLog e a) (locateData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdx = addr (rowBase a) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r11 = addr (header a) := by
  let s460 := s
  have h460 : Ready e a s460 460 := h
  have b460 : s460.mem.read = s.mem.read := rfl
  generalize st460 : step (i460 a.preset) s460 = s464
  obtain ⟨pc460,l460,df460,m460,d460,r460⟩ := exec460 a.preset h460.live st460.symm
  have p460 := single ha h460 (i460 a.preset) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st460.symm (xs:=[]) rfl
  have h464 : Ready e a s464 464 := h460.move pc460 l460 df460 m460 .rdx (by simp [sysvCalleeSaved])
    r460 (by rw [r460 _ (by decide)];exact h460.slot)
  have x460 : s464.regs.get .rdx = addr (firstSlot a (chosen a)) := by rw [d460,grdx,shiftStart]
  have b464 : s464.mem.read = s.mem.read := by rw [m460]
  generalize st464 : step (i464 a.preset) s464 = s471
  obtain ⟨pc464,l464,df464,m464,d464,r464⟩ := exec464 a.preset h464.live st464.symm
  have p464 := single ha h464 (i464 a.preset) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st464.symm (xs:=[]) rfl
  have h471 : Ready e a s471 471 := h464.move pc464 l464 df464 m464 .rdx (by simp [sysvCalleeSaved])
    r464 (by rw [r464 _ (by decide)];exact h464.slot)
  have x464 : s471.regs.get .rdx = addr (rowIndex a) := by rw [d464,x460];have hm : ((if a.preset = .mainnet then 8191 else 63) : Val) = addr (history a-1) := (by unfold history;generalize a.preset = pr;cases pr <;> rfl);rw [hm];exact ring a
  have b471 : s471.mem.read = s.mem.read := by rw [m464];exact b464
  generalize st471 : step i471 s471 = s475
  obtain ⟨pc471,l471,df471,m471,d471,r471⟩ := exec471 h471.live st471.symm
  have p471 := single ha h471 i471 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st471.symm (xs:=[]) rfl
  have h475 : Ready e a s475 475 := h471.move pc471 l471 df471 m471 .rdx (by simp [sysvCalleeSaved])
    r471 (by rw [r471 _ (by decide)];exact h471.slot)
  have x471 : s475.regs.get .rdx = addr (rowIndex a*32) := by rw [d471,x464,leftShift]
  have b475 : s475.mem.read = s.mem.read := by rw [m471];exact b471
  generalize st475 : step i475 s475 = s478
  obtain ⟨pc475,l475,df475,m475,cf475,d475,r475⟩ := exec475 h475.live st475.symm
  have p475 := single ha h475 i475 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st475.symm (xs:=[]) rfl
  have h478 : Ready e a s478 478 := h475.move pc475 l475 df475 m475 .rdx (by simp [sysvCalleeSaved])
    r475 (by rw [r475 _ (by decide)];exact h475.slot)
  have x475 : s478.regs.get .rdx = addr (rowBase a) := by rw [d475,x471,r471 .rdi (by decide),r464 .rdi (by decide),r460 .rdi (by decide),grdi];exact plusAddr (rowIndex a*32) (a.state) (rowBase a) (by unfold rowBase;omega)
  have b478 : s478.mem.read = s.mem.read := by rw [m475];exact b475
  exact ⟨_,
    h478,
    (((p460.join p464).join p471).join p475),
    b478,
    x475,
    (by rw [r475 .r8 (by decide), r471 .r8 (by decide), r464 .r8 (by decide), r460 .r8 (by decide), gr8]),
    (by rw [r475 .r11 (by decide), r471 .r11 (by decide), r464 .r11 (by decide), r460 .r11 (by decide), gr11])⟩

end Lantern.Proofs.X86_64.WeighJustificationAndFinalization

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

def select3Log (e : Env) (_a : Args) : Log := [
    entry e 351 i351,
    entry e 354 i354]

def select3Data (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runSelect3 (ha : admitted e m a) (_he : Entry m a)
    (h : Ready e a s 351)
    (grdi : s.regs.get .rdi = addr (a.state))
    (_grsi : s.regs.get .rsi = addr (src))
    (grdx : s.regs.get .rdx = addr (pick a))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (current a))
    (gr10 : s.regs.get .r10 = addr (bits a))
    (gr11 : s.regs.get .r11 = addr (header a)) :
    ∃ t, Ready e a t 358 ∧
      Segment e s t (select3Log e a) (select3Data e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr (cell a 6) ∧
      t.regs.get .rdx = addr (pick a) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (current a) ∧
      t.regs.get .r10 = addr (bits a) ∧
      t.regs.get .r11 = addr (header a) := by
  let s351 := s
  have h351 : Ready e a s351 351 := h
  have b351 : s351.mem.read = s.mem.read := rfl
  generalize st351 : step i351 s351 = s354
  obtain ⟨pc351,l351,df351,m351,d351,r351⟩ := exec351 h351.live st351.symm
  have p351 := single ha h351 i351 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st351.symm (xs:=[]) rfl
  have h354 : Ready e a s354 354 := h351.move pc351 l351 df351 m351 .rsi (by simp [sysvCalleeSaved])
    r351 (by rw [r351 _ (by decide)];exact h351.slot)
  have x351 : s354.regs.get .rsi = addr (header a) := by rw [d351,gr11]
  have b354 : s354.mem.read = s.mem.read := by rw [m351]
  generalize st354 : step i354 s354 = s358
  obtain ⟨pc354,l354,df354,m354,cf354,d354,r354⟩ := exec354 h354.live st354.symm
  have p354 := single ha h354 i354 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st354.symm (xs:=[]) rfl
  have h358 : Ready e a s358 358 := h354.move pc354 l354 df354 m354 .rsi (by simp [sysvCalleeSaved])
    r354 (by rw [r354 _ (by decide)];exact h354.slot)
  have x354 : s358.regs.get .rsi = addr (cell a 6) := by rw [d354,x351];exact plusAddr (header a) (48) (cell a 6) (by rfl)
  have b358 : s358.mem.read = s.mem.read := by rw [m354];exact b354
  exact ⟨_,
    h358,
    (p351.join p354),
    b358,
    (by rw [r354 .rdi (by decide), r351 .rdi (by decide), grdi]),
    x354,
    (by rw [r354 .rdx (by decide), r351 .rdx (by decide), grdx]),
    (by rw [r354 .r8 (by decide), r351 .r8 (by decide), gr8]),
    (by rw [r354 .r9 (by decide), r351 .r9 (by decide), gr9]),
    (by rw [r354 .r10 (by decide), r351 .r10 (by decide), gr10]),
    (by rw [r354 .r11 (by decide), r351 .r11 (by decide), gr11])⟩

end Lantern.Proofs.X86_64.WeighJustificationAndFinalization

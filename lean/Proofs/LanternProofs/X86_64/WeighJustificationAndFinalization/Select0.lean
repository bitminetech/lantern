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

def select0Log (e : Env) (_a : Args) : Log := [
    entry e 234 i234,
    entry e 237 i237]

def select0Data (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runSelect0 (ha : admitted e m a) (_he : Entry m a)
    (h : Ready e a s 234)
    (grdi : s.regs.get .rdi = addr (a.state))
    (_grsi : s.regs.get .rsi = addr (src))
    (grdx : s.regs.get .rdx = addr (pick a))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (current a))
    (gr10 : s.regs.get .r10 = addr (bits a))
    (gr11 : s.regs.get .r11 = addr (header a)) :
    ∃ t, Ready e a t 241 ∧
      Segment e s t (select0Log e a) (select0Data e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr (cell a 1) ∧
      t.regs.get .rdx = addr (pick a) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (current a) ∧
      t.regs.get .r10 = addr (bits a) ∧
      t.regs.get .r11 = addr (header a) := by
  let s234 := s
  have h234 : Ready e a s234 234 := h
  have b234 : s234.mem.read = s.mem.read := rfl
  generalize st234 : step i234 s234 = s237
  obtain ⟨pc234,l234,df234,m234,d234,r234⟩ := exec234 h234.live st234.symm
  have p234 := single ha h234 i234 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st234.symm (xs:=[]) rfl
  have h237 : Ready e a s237 237 := h234.move pc234 l234 df234 m234 .rsi (by simp [sysvCalleeSaved])
    r234 (by rw [r234 _ (by decide)];exact h234.slot)
  have x234 : s237.regs.get .rsi = addr (header a) := by rw [d234,gr11]
  have b237 : s237.mem.read = s.mem.read := by rw [m234]
  generalize st237 : step i237 s237 = s241
  obtain ⟨pc237,l237,df237,m237,cf237,d237,r237⟩ := exec237 h237.live st237.symm
  have p237 := single ha h237 i237 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st237.symm (xs:=[]) rfl
  have h241 : Ready e a s241 241 := h237.move pc237 l237 df237 m237 .rsi (by simp [sysvCalleeSaved])
    r237 (by rw [r237 _ (by decide)];exact h237.slot)
  have x237 : s241.regs.get .rsi = addr (cell a 1) := by rw [d237,x234];exact plusAddr (header a) (8) (cell a 1) (by rfl)
  have b241 : s241.mem.read = s.mem.read := by rw [m237];exact b237
  exact ⟨_,
    h241,
    (p234.join p237),
    b241,
    (by rw [r237 .rdi (by decide), r234 .rdi (by decide), grdi]),
    x237,
    (by rw [r237 .rdx (by decide), r234 .rdx (by decide), grdx]),
    (by rw [r237 .r8 (by decide), r234 .r8 (by decide), gr8]),
    (by rw [r237 .r9 (by decide), r234 .r9 (by decide), gr9]),
    (by rw [r237 .r10 (by decide), r234 .r10 (by decide), gr10]),
    (by rw [r237 .r11 (by decide), r234 .r11 (by decide), gr11])⟩

end Lantern.Proofs.X86_64.WeighJustificationAndFinalization

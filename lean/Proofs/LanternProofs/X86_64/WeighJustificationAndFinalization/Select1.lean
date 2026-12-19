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

def select1Log (e : Env) (_a : Args) : Log := [
    entry e 273 i273,
    entry e 276 i276]

def select1Data (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runSelect1 (ha : admitted e m a) (_he : Entry m a)
    (h : Ready e a s 273)
    (grdi : s.regs.get .rdi = addr (a.state))
    (_grsi : s.regs.get .rsi = addr (src))
    (grdx : s.regs.get .rdx = addr (pick a))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (current a))
    (gr10 : s.regs.get .r10 = addr (bits a))
    (gr11 : s.regs.get .r11 = addr (header a)) :
    ∃ t, Ready e a t 280 ∧
      Segment e s t (select1Log e a) (select1Data e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr (cell a 1) ∧
      t.regs.get .rdx = addr (pick a) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (current a) ∧
      t.regs.get .r10 = addr (bits a) ∧
      t.regs.get .r11 = addr (header a) := by
  let s273 := s
  have h273 : Ready e a s273 273 := h
  have b273 : s273.mem.read = s.mem.read := rfl
  generalize st273 : step i273 s273 = s276
  obtain ⟨pc273,l273,df273,m273,d273,r273⟩ := exec273 h273.live st273.symm
  have p273 := single ha h273 i273 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st273.symm (xs:=[]) rfl
  have h276 : Ready e a s276 276 := h273.move pc273 l273 df273 m273 .rsi (by simp [sysvCalleeSaved])
    r273 (by rw [r273 _ (by decide)];exact h273.slot)
  have x273 : s276.regs.get .rsi = addr (header a) := by rw [d273,gr11]
  have b276 : s276.mem.read = s.mem.read := by rw [m273]
  generalize st276 : step i276 s276 = s280
  obtain ⟨pc276,l276,df276,m276,cf276,d276,r276⟩ := exec276 h276.live st276.symm
  have p276 := single ha h276 i276 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st276.symm (xs:=[]) rfl
  have h280 : Ready e a s280 280 := h276.move pc276 l276 df276 m276 .rsi (by simp [sysvCalleeSaved])
    r276 (by rw [r276 _ (by decide)];exact h276.slot)
  have x276 : s280.regs.get .rsi = addr (cell a 1) := by rw [d276,x273];exact plusAddr (header a) (8) (cell a 1) (by rfl)
  have b280 : s280.mem.read = s.mem.read := by rw [m276];exact b276
  exact ⟨_,
    h280,
    (p273.join p276),
    b280,
    (by rw [r276 .rdi (by decide), r273 .rdi (by decide), grdi]),
    x276,
    (by rw [r276 .rdx (by decide), r273 .rdx (by decide), grdx]),
    (by rw [r276 .r8 (by decide), r273 .r8 (by decide), gr8]),
    (by rw [r276 .r9 (by decide), r273 .r9 (by decide), gr9]),
    (by rw [r276 .r10 (by decide), r273 .r10 (by decide), gr10]),
    (by rw [r276 .r11 (by decide), r273 .r11 (by decide), gr11])⟩

end Lantern.Proofs.X86_64.WeighJustificationAndFinalization

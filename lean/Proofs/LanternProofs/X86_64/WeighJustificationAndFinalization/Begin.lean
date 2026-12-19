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

def beginLog (e : Env) (_a : Args) : Log := [
    entry e 195 i195]

def beginData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runBegin (ha : admitted e m a) (_he : Entry m a)
    (h : Ready e a s 195)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (pick a))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (current a))
    (gr10 : s.regs.get .r10 = addr (bits a))
    (gr11 : s.regs.get .r11 = addr (header a)) :
    ∃ t, Ready e a t 202 ∧
      Segment e s t (beginLog e a) (beginData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr (0) ∧
      t.regs.get .rdx = addr (pick a) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (current a) ∧
      t.regs.get .r10 = addr (bits a) ∧
      t.regs.get .r11 = addr (header a) := by
  let s195 := s
  have h195 : Ready e a s195 195 := h
  have b195 : s195.mem.read = s.mem.read := rfl
  generalize st195 : step i195 s195 = s202
  obtain ⟨pc195,l195,df195,m195,d195,r195⟩ := exec195 h195.live st195.symm
  have p195 := single ha h195 i195 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st195.symm (xs:=[]) rfl
  have h202 : Ready e a s202 202 := h195.move pc195 l195 df195 m195 .rsi (by simp [sysvCalleeSaved])
    r195 (by rw [r195 _ (by decide)];exact h195.slot)
  have x195 : s202.regs.get .rsi = addr (0) := by exact d195
  have b202 : s202.mem.read = s.mem.read := by rw [m195]
  exact ⟨_,
    h202,
    p195,
    b202,
    (by rw [r195 .rdi (by decide), grdi]),
    x195,
    (by rw [r195 .rdx (by decide), grdx]),
    (by rw [r195 .r8 (by decide), gr8]),
    (by rw [r195 .r9 (by decide), gr9]),
    (by rw [r195 .r10 (by decide), gr10]),
    (by rw [r195 .r11 (by decide), gr11])⟩

end Lantern.Proofs.X86_64.WeighJustificationAndFinalization

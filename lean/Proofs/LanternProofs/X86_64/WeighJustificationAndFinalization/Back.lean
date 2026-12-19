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

def backLog (e : Env) (_a : Args) : Log := [
    entry e 85 i85]

def backData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runBack (ha : admitted e m a) (_he : Entry m a)
    (_ok : current a ≠ 0)
    (h : Ready e a s 85)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr ((a.total.toNat+a.total.toNat)))
    (grdx : s.regs.get .rdx = addr (current a))
    (grcx : s.regs.get .rcx = addr (a.currPtr))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (current a))
    (gr10 : s.regs.get .r10 = addr (shifted a))
    (gr11 : s.regs.get .r11 = addr (header a)) :
    ∃ t, Ready e a t 89 ∧
      Segment e s t (backLog e a) (backData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr ((a.total.toNat+a.total.toNat)) ∧
      t.regs.get .rdx = addr (previous a) ∧
      t.regs.get .rcx = addr (a.currPtr) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (current a) ∧
      t.regs.get .r10 = addr (shifted a) ∧
      t.regs.get .r11 = addr (header a) := by
  let s85 := s
  have h85 : Ready e a s85 85 := h
  have b85 : s85.mem.read = s.mem.read := rfl
  generalize st85 : step i85 s85 = s89
  obtain ⟨pc85,l85,df85,m85,d85,r85⟩ := exec85 h85.live st85.symm
  have p85 := single ha h85 i85 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st85.symm (xs:=[]) rfl
  have h89 : Ready e a s89 89 := h85.move pc85 l85 df85 m85 .rdx (by simp [sysvCalleeSaved])
    r85 (by rw [r85 _ (by decide)];exact h85.slot)
  have x85 : s89.regs.get .rdx = addr (previous a) := by rw [d85,grdx];exact addrDiff (by omega : 1 ≤ current a)
  have b89 : s89.mem.read = s.mem.read := by rw [m85]
  exact ⟨_,
    h89,
    p85,
    b89,
    (by rw [r85 .rdi (by decide), grdi]),
    (by rw [r85 .rsi (by decide), grsi]),
    x85,
    (by rw [r85 .rcx (by decide), grcx]),
    (by rw [r85 .r8 (by decide), gr8]),
    (by rw [r85 .r9 (by decide), gr9]),
    (by rw [r85 .r10 (by decide), gr10]),
    (by rw [r85 .r11 (by decide), gr11])⟩

end Lantern.Proofs.X86_64.WeighJustificationAndFinalization

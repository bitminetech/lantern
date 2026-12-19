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

def compare0Log (e : Env) (_a : Args) : Log := [
    entry e 229 i229,
    entry e 232 i232]

def compare0Data (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runCompare0 (ha : admitted e m a) (_he : Entry m a)
    (ok : (a.words 1).toNat+3 < 2^64)
    (h : Ready e a s 229)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (src))
    (grdx : s.regs.get .rdx = addr (pick a))
    (grcx : s.regs.get .rcx = addr ((a.words 1).toNat+3))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (current a))
    (gr10 : s.regs.get .r10 = addr (bits a))
    (gr11 : s.regs.get .r11 = addr (header a)) :
    ∃ t, Ready e a t (if (a.words 1).toNat+3 ≠ current a then 241 else 234) ∧
      Segment e s t (compare0Log e a) (compare0Data e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr (src) ∧
      t.regs.get .rdx = addr (pick a) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (current a) ∧
      t.regs.get .r10 = addr (bits a) ∧
      t.regs.get .r11 = addr (header a) := by
  let s229 := s
  have h229 : Ready e a s229 229 := h
  have b229 : s229.mem.read = s.mem.read := rfl
  generalize st229 : step i229 s229 = s232
  obtain ⟨pc229,l229,df229,m229,cf229,zf229,r229⟩ := exec229 h229.live st229.symm
  have p229 := single ha h229 i229 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st229.symm (xs:=[]) rfl
  have h232 : Ready e a s232 232 := h229.store pc229 l229 df229 r229 (by unfold Frame;rw [m229];exact h229.frame) rfl
  have b232 : s232.mem.read = s.mem.read := by rw [m229]
  obtain ⟨s234,h234,p232,m232,r232⟩ := branch232 ha h232 ((a.words 1).toNat+3 ≠ current a) (by
      simp only [Cc.eval,zf229];rw [grcx,gr9];exact notEq ok (show current a < 2^64 by have := epochBound a;omega))
  have b234 : s234.mem.read = s.mem.read := by rw [m232];exact b232
  exact ⟨_,
    h234,
    (p229.join p232),
    b234,
    (by rw [r232, r229, grdi]),
    (by rw [r232, r229, grsi]),
    (by rw [r232, r229, grdx]),
    (by rw [r232, r229, gr8]),
    (by rw [r232, r229, gr9]),
    (by rw [r232, r229, gr10]),
    (by rw [r232, r229, gr11])⟩

end Lantern.Proofs.X86_64.WeighJustificationAndFinalization

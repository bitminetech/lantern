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

def finalLog (e : Env) (_a : Args) : Log := [
    entry e 358 i358,
    entry e 362 i362]

def finalData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runFinal (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a s 358)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (source a))
    (grdx : s.regs.get .rdx = addr (pick a))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (_gr9 : s.regs.get .r9 = addr (current a))
    (gr10 : s.regs.get .r10 = addr (bits a))
    (gr11 : s.regs.get .r11 = addr (header a)) :
    ∃ t, Ready e a t (if source a = 0 then 403 else 364) ∧
      Segment e s t (finalLog e a) (finalData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr (source a) ∧
      t.regs.get .rdx = addr (pick a) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r10 = addr (bits a) ∧
      t.regs.get .r11 = addr (header a) := by
  let s358 := s
  have h358 : Ready e a s358 358 := h
  have b358 : s358.mem.read = s.mem.read := rfl
  generalize st358 : step i358 s358 = s362
  obtain ⟨pc358,l358,df358,m358,cf358,zf358,r358⟩ := exec358 h358.live st358.symm
  have p358 := single ha h358 i358 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st358.symm (xs:=[]) rfl
  have h362 : Ready e a s362 362 := h358.store pc358 l358 df358 r358 (by unfold Frame;rw [m358];exact h358.frame) rfl
  have b362 : s362.mem.read = s.mem.read := by rw [m358]
  obtain ⟨s364,h364,p362,m362,r362⟩ := branch362 ha h362 (source a = 0) (by
      simp only [Cc.eval,zf358];rw [grsi];exact wordEq (srcSmall he) (show 0 < 2^64 by decide))
  have b364 : s364.mem.read = s.mem.read := by rw [m362];exact b362
  exact ⟨_,
    h364,
    (p358.join p362),
    b364,
    (by rw [r362, r358, grdi]),
    (by rw [r362, r358, grsi]),
    (by rw [r362, r358, grdx]),
    (by rw [r362, r358, gr8]),
    (by rw [r362, r358, gr10]),
    (by rw [r362, r358, gr11])⟩

end Lantern.Proofs.X86_64.WeighJustificationAndFinalization

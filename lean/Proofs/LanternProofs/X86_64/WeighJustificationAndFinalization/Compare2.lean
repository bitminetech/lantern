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

def compare2Log (e : Env) (_a : Args) : Log := [
    entry e 307 i307,
    entry e 310 i310]

def compare2Data (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runCompare2 (ha : admitted e m a) (_he : Entry m a)
    (ok : (a.words 6).toNat+2 < 2^64)
    (h : Ready e a s 307)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (src))
    (grdx : s.regs.get .rdx = addr (pick a))
    (grcx : s.regs.get .rcx = addr ((a.words 6).toNat+2))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (current a))
    (gr10 : s.regs.get .r10 = addr (bits a))
    (gr11 : s.regs.get .r11 = addr (header a)) :
    ∃ t, Ready e a t (if (a.words 6).toNat+2 ≠ current a then 319 else 312) ∧
      Segment e s t (compare2Log e a) (compare2Data e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr (src) ∧
      t.regs.get .rdx = addr (pick a) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (current a) ∧
      t.regs.get .r10 = addr (bits a) ∧
      t.regs.get .r11 = addr (header a) := by
  let s307 := s
  have h307 : Ready e a s307 307 := h
  have b307 : s307.mem.read = s.mem.read := rfl
  generalize st307 : step i307 s307 = s310
  obtain ⟨pc307,l307,df307,m307,cf307,zf307,r307⟩ := exec307 h307.live st307.symm
  have p307 := single ha h307 i307 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st307.symm (xs:=[]) rfl
  have h310 : Ready e a s310 310 := h307.store pc307 l307 df307 r307 (by unfold Frame;rw [m307];exact h307.frame) rfl
  have b310 : s310.mem.read = s.mem.read := by rw [m307]
  obtain ⟨s312,h312,p310,m310,r310⟩ := branch310 ha h310 ((a.words 6).toNat+2 ≠ current a) (by
      simp only [Cc.eval,zf307];rw [grcx,gr9];exact notEq ok (show current a < 2^64 by have := epochBound a;omega))
  have b312 : s312.mem.read = s.mem.read := by rw [m310];exact b310
  exact ⟨_,
    h312,
    (p307.join p310),
    b312,
    (by rw [r310, r307, grdi]),
    (by rw [r310, r307, grsi]),
    (by rw [r310, r307, grdx]),
    (by rw [r310, r307, gr8]),
    (by rw [r310, r307, gr9]),
    (by rw [r310, r307, gr10]),
    (by rw [r310, r307, gr11])⟩

end Lantern.Proofs.X86_64.WeighJustificationAndFinalization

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

def compare3Log (e : Env) (_a : Args) : Log := [
    entry e 346 i346,
    entry e 349 i349]

def compare3Data (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runCompare3 (ha : admitted e m a) (_he : Entry m a)
    (ok : (a.words 6).toNat+1 < 2^64)
    (h : Ready e a s 346)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (src))
    (grdx : s.regs.get .rdx = addr (pick a))
    (grcx : s.regs.get .rcx = addr ((a.words 6).toNat+1))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (current a))
    (gr10 : s.regs.get .r10 = addr (bits a))
    (gr11 : s.regs.get .r11 = addr (header a)) :
    ∃ t, Ready e a t (if (a.words 6).toNat+1 ≠ current a then 358 else 351) ∧
      Segment e s t (compare3Log e a) (compare3Data e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr (src) ∧
      t.regs.get .rdx = addr (pick a) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (current a) ∧
      t.regs.get .r10 = addr (bits a) ∧
      t.regs.get .r11 = addr (header a) := by
  let s346 := s
  have h346 : Ready e a s346 346 := h
  have b346 : s346.mem.read = s.mem.read := rfl
  generalize st346 : step i346 s346 = s349
  obtain ⟨pc346,l346,df346,m346,cf346,zf346,r346⟩ := exec346 h346.live st346.symm
  have p346 := single ha h346 i346 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st346.symm (xs:=[]) rfl
  have h349 : Ready e a s349 349 := h346.store pc346 l346 df346 r346 (by unfold Frame;rw [m346];exact h346.frame) rfl
  have b349 : s349.mem.read = s.mem.read := by rw [m346]
  obtain ⟨s351,h351,p349,m349,r349⟩ := branch349 ha h349 ((a.words 6).toNat+1 ≠ current a) (by
      simp only [Cc.eval,zf346];rw [grcx,gr9];exact notEq ok (show current a < 2^64 by have := epochBound a;omega))
  have b351 : s351.mem.read = s.mem.read := by rw [m349];exact b349
  exact ⟨_,
    h351,
    (p346.join p349),
    b351,
    (by rw [r349, r346, grdi]),
    (by rw [r349, r346, grsi]),
    (by rw [r349, r346, grdx]),
    (by rw [r349, r346, gr8]),
    (by rw [r349, r346, gr9]),
    (by rw [r349, r346, gr10]),
    (by rw [r349, r346, gr11])⟩

end Lantern.Proofs.X86_64.WeighJustificationAndFinalization

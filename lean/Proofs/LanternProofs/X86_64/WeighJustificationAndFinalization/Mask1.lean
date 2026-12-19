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

def mask1Log (e : Env) (_a : Args) : Log := [
    entry e 241 i241,
    entry e 244 i244,
    entry e 248 i248,
    entry e 252 i252]

def mask1Data (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runMask1 (ha : admitted e m a) (_he : Entry m a)
    (h : Ready e a s 241)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (src))
    (grdx : s.regs.get .rdx = addr (pick a))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (current a))
    (gr10 : s.regs.get .r10 = addr (bits a))
    (gr11 : s.regs.get .r11 = addr (header a)) :
    ∃ t, Ready e a t (if (bits a &&& 6) ≠ 6 then 280 else 254) ∧
      Segment e s t (mask1Log e a) (mask1Data e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr (src) ∧
      t.regs.get .rdx = addr (pick a) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (current a) ∧
      t.regs.get .r10 = addr (bits a) ∧
      t.regs.get .r11 = addr (header a) := by
  let s241 := s
  have h241 : Ready e a s241 241 := h
  have b241 : s241.mem.read = s.mem.read := rfl
  generalize st241 : step i241 s241 = s244
  obtain ⟨pc241,l241,df241,m241,d241,r241⟩ := exec241 h241.live st241.symm
  have p241 := single ha h241 i241 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st241.symm (xs:=[]) rfl
  have h244 : Ready e a s244 244 := h241.move pc241 l241 df241 m241 .rax (by simp [sysvCalleeSaved])
    r241 (by rw [r241 _ (by decide)];exact h241.slot)
  have x241 : s244.regs.get .rax = addr (bits a) := by rw [d241,gr10]
  have b244 : s244.mem.read = s.mem.read := by rw [m241]
  generalize st244 : step i244 s244 = s248
  obtain ⟨pc244,l244,df244,m244,d244,r244⟩ := exec244 h244.live st244.symm
  have p244 := single ha h244 i244 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st244.symm (xs:=[]) rfl
  have h248 : Ready e a s248 248 := h244.move pc244 l244 df244 m244 .rax (by simp [sysvCalleeSaved])
    r244 (by rw [r244 _ (by decide)];exact h244.slot)
  have x244 : s248.regs.get .rax = addr (bits a &&& 6) := by rw [d244,x241];exact andAddr (bits a) 6
  have b248 : s248.mem.read = s.mem.read := by rw [m244];exact b244
  generalize st248 : step i248 s248 = s252
  obtain ⟨pc248,l248,df248,m248,cf248,zf248,r248⟩ := exec248 h248.live st248.symm
  have p248 := single ha h248 i248 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st248.symm (xs:=[]) rfl
  have h252 : Ready e a s252 252 := h248.store pc248 l248 df248 r248 (by unfold Frame;rw [m248];exact h248.frame) rfl
  have b252 : s252.mem.read = s.mem.read := by rw [m248];exact b248
  obtain ⟨s254,h254,p252,m252,r252⟩ := branch252 ha h252 ((bits a &&& 6) ≠ 6) (by
      simp only [Cc.eval,zf248];rw [x244];exact notEq (show (bits a &&& 6) < 2^64 by exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)) (show 6 < 2^64 by decide))
  have b254 : s254.mem.read = s.mem.read := by rw [m252];exact b252
  exact ⟨_,
    h254,
    (((p241.join p244).join p248).join p252),
    b254,
    (by rw [r252, r248, r244 .rdi (by decide), r241 .rdi (by decide), grdi]),
    (by rw [r252, r248, r244 .rsi (by decide), r241 .rsi (by decide), grsi]),
    (by rw [r252, r248, r244 .rdx (by decide), r241 .rdx (by decide), grdx]),
    (by rw [r252, r248, r244 .r8 (by decide), r241 .r8 (by decide), gr8]),
    (by rw [r252, r248, r244 .r9 (by decide), r241 .r9 (by decide), gr9]),
    (by rw [r252, r248, r244 .r10 (by decide), r241 .r10 (by decide), gr10]),
    (by rw [r252, r248, r244 .r11 (by decide), r241 .r11 (by decide), gr11])⟩

end Lantern.Proofs.X86_64.WeighJustificationAndFinalization

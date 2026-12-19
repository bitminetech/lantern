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

def compare1Log (e : Env) (_a : Args) : Log := [
    entry e 268 i268,
    entry e 271 i271]

def compare1Data (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runCompare1 (ha : admitted e m a) (_he : Entry m a)
    (ok : (a.words 1).toNat+2 < 2^64)
    (h : Ready e a s 268)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (src))
    (grdx : s.regs.get .rdx = addr (pick a))
    (grcx : s.regs.get .rcx = addr ((a.words 1).toNat+2))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (current a))
    (gr10 : s.regs.get .r10 = addr (bits a))
    (gr11 : s.regs.get .r11 = addr (header a)) :
    ∃ t, Ready e a t (if (a.words 1).toNat+2 ≠ current a then 280 else 273) ∧
      Segment e s t (compare1Log e a) (compare1Data e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr (src) ∧
      t.regs.get .rdx = addr (pick a) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (current a) ∧
      t.regs.get .r10 = addr (bits a) ∧
      t.regs.get .r11 = addr (header a) := by
  let s268 := s
  have h268 : Ready e a s268 268 := h
  have b268 : s268.mem.read = s.mem.read := rfl
  generalize st268 : step i268 s268 = s271
  obtain ⟨pc268,l268,df268,m268,cf268,zf268,r268⟩ := exec268 h268.live st268.symm
  have p268 := single ha h268 i268 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st268.symm (xs:=[]) rfl
  have h271 : Ready e a s271 271 := h268.store pc268 l268 df268 r268 (by unfold Frame;rw [m268];exact h268.frame) rfl
  have b271 : s271.mem.read = s.mem.read := by rw [m268]
  obtain ⟨s273,h273,p271,m271,r271⟩ := branch271 ha h271 ((a.words 1).toNat+2 ≠ current a) (by
      simp only [Cc.eval,zf268];rw [grcx,gr9];exact notEq ok (show current a < 2^64 by have := epochBound a;omega))
  have b273 : s273.mem.read = s.mem.read := by rw [m271];exact b271
  exact ⟨_,
    h273,
    (p268.join p271),
    b273,
    (by rw [r271, r268, grdi]),
    (by rw [r271, r268, grsi]),
    (by rw [r271, r268, grdx]),
    (by rw [r271, r268, gr8]),
    (by rw [r271, r268, gr9]),
    (by rw [r271, r268, gr10]),
    (by rw [r271, r268, gr11])⟩

end Lantern.Proofs.X86_64.WeighJustificationAndFinalization

import LanternProofs.ParticipationMatching
import LanternProofs.GetUnslashedParticipatingIndices
import LanternProofs.X86_64.GetUnslashedParticipatingIndices.Branches

namespace Lantern.Proofs.X86_64.GetUnslashedParticipatingIndices

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetUnslashedParticipatingIndices
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.GetUnslashedParticipatingIndices
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {j : Nat}

def bumpLog (e : Env) (_a : Args) : Log := [
    entry e 185 i185]

def bumpData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runBump (ha : admitted e m a) (_he : Entry m a)
    (h : Ready e a s 185)
    (grdi : s.regs.get .rdi = addr (source a idx))
    (grsi : s.regs.get .rsi = addr (atFlag a idx))
    (grdx : s.regs.get .rdx = addr (a.epoch))
    (grcx : s.regs.get .rcx = addr (a.bit))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (a.validators))
    (gr10 : s.regs.get .r10 = addr (idx))
    (gr11 : s.regs.get .r11 = addr (j)) :
    ∃ t, Ready e a t 189 ∧
      Segment e s t (bumpLog e a) (bumpData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (source a idx) ∧
      t.regs.get .rsi = addr (atFlag a idx) ∧
      t.regs.get .rdx = addr (a.epoch) ∧
      t.regs.get .rcx = addr (a.bit) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (a.validators) ∧
      t.regs.get .r10 = addr (idx) ∧
      t.regs.get .r11 = addr (j+1) := by
  let s185 := s
  have h185 : Ready e a s185 185 := h
  have b185 : s185.mem.read = s.mem.read := rfl
  generalize st185 : step i185 s185 = s189
  obtain ⟨pc185,l185,df185,m185,d185,r185⟩ := exec185 h185.live st185.symm
  have p185 := single ha h185 i185 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st185.symm (xs:=[]) rfl
  have h189 : Ready e a s189 189 := h185.move pc185 l185 df185 m185 .r11 (by simp [sysvCalleeSaved])
    r185 (by rw [r185 _ (by decide)];exact h185.slot)
  have x185 : s189.regs.get .r11 = addr (j+1) := by rw [d185,gr11];exact (BitVec.ofNat_add (j) 1).symm
  have b189 : s189.mem.read = s.mem.read := by rw [m185]
  exact ⟨_,
    h189,
    p185,
    b189,
    (by rw [r185 .rdi (by decide), grdi]),
    (by rw [r185 .rsi (by decide), grsi]),
    (by rw [r185 .rdx (by decide), grdx]),
    (by rw [r185 .rcx (by decide), grcx]),
    (by rw [r185 .r8 (by decide), gr8]),
    (by rw [r185 .r9 (by decide), gr9]),
    (by rw [r185 .r10 (by decide), gr10]),
    x185⟩

end Lantern.Proofs.X86_64.GetUnslashedParticipatingIndices

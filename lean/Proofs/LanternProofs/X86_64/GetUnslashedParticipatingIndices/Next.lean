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

def nextLog (e : Env) (_a : Args) : Log := [
    entry e 189 i189,
    entry e 196 i196,
    entry e 200 i200,
    entry e 204 i204]

def nextData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runNext (ha : admitted e m a) (_he : Entry m a)
    (h : Ready e a s 189)
    (grdi : s.regs.get .rdi = addr (source a idx))
    (grsi : s.regs.get .rsi = addr (atFlag a idx))
    (grdx : s.regs.get .rdx = addr (a.epoch))
    (grcx : s.regs.get .rcx = addr (a.bit))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (a.validators))
    (gr10 : s.regs.get .r10 = addr (idx))
    (gr11 : s.regs.get .r11 = addr (j)) :
    ∃ t, Ready e a t 126 ∧
      Segment e s t (nextLog e a) (nextData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (source a (idx+1)) ∧
      t.regs.get .rsi = addr (atFlag a (idx+1)) ∧
      t.regs.get .rdx = addr (a.epoch) ∧
      t.regs.get .rcx = addr (a.bit) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (a.validators) ∧
      t.regs.get .r10 = addr (idx+1) ∧
      t.regs.get .r11 = addr (j) := by
  let s189 := s
  have h189 : Ready e a s189 189 := h
  have b189 : s189.mem.read = s.mem.read := rfl
  generalize st189 : step i189 s189 = s196
  obtain ⟨pc189,l189,df189,m189,d189,r189⟩ := exec189 h189.live st189.symm
  have p189 := single ha h189 i189 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st189.symm (xs:=[]) rfl
  have h196 : Ready e a s196 196 := h189.move pc189 l189 df189 m189 .rdi (by simp [sysvCalleeSaved])
    r189 (by rw [r189 _ (by decide)];exact h189.slot)
  have x189 : s196.regs.get .rdi = addr (source a (idx+1)) := by rw [d189,grdi];exact sourceNext a idx
  have b196 : s196.mem.read = s.mem.read := by rw [m189]
  generalize st196 : step i196 s196 = s200
  obtain ⟨pc196,l196,df196,m196,d196,r196⟩ := exec196 h196.live st196.symm
  have p196 := single ha h196 i196 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st196.symm (xs:=[]) rfl
  have h200 : Ready e a s200 200 := h196.move pc196 l196 df196 m196 .rsi (by simp [sysvCalleeSaved])
    r196 (by rw [r196 _ (by decide)];exact h196.slot)
  have x196 : s200.regs.get .rsi = addr (atFlag a (idx+1)) := by rw [d196,r189 .rsi (by decide),grsi];exact flagNext a idx
  have b200 : s200.mem.read = s.mem.read := by rw [m196];exact b196
  generalize st200 : step i200 s200 = s204
  obtain ⟨pc200,l200,df200,m200,d200,r200⟩ := exec200 h200.live st200.symm
  have p200 := single ha h200 i200 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st200.symm (xs:=[]) rfl
  have h204 : Ready e a s204 204 := h200.move pc200 l200 df200 m200 .r10 (by simp [sysvCalleeSaved])
    r200 (by rw [r200 _ (by decide)];exact h200.slot)
  have x200 : s204.regs.get .r10 = addr (idx+1) := by rw [d200,r196 .r10 (by decide),r189 .r10 (by decide),gr10];exact (BitVec.ofNat_add (idx) 1).symm
  have b204 : s204.mem.read = s.mem.read := by rw [m200];exact b200
  obtain ⟨s206,h206,p204,m204,r204⟩ := back204 ha h204
  have b206 : s206.mem.read = s.mem.read := by rw [m204];exact b204
  exact ⟨_,
    h206,
    (((p189.join p196).join p200).join p204),
    b206,
    (by rw [r204, r200 .rdi (by decide), r196 .rdi (by decide), x189]),
    (by rw [r204, r200 .rsi (by decide), x196]),
    (by rw [r204, r200 .rdx (by decide), r196 .rdx (by decide), r189 .rdx (by decide), grdx]),
    (by rw [r204, r200 .rcx (by decide), r196 .rcx (by decide), r189 .rcx (by decide), grcx]),
    (by rw [r204, r200 .r8 (by decide), r196 .r8 (by decide), r189 .r8 (by decide), gr8]),
    (by rw [r204, r200 .r9 (by decide), r196 .r9 (by decide), r189 .r9 (by decide), gr9]),
    (by rw [r204, x200]),
    (by rw [r204, r200 .r11 (by decide), r196 .r11 (by decide), r189 .r11 (by decide), gr11])⟩

end Lantern.Proofs.X86_64.GetUnslashedParticipatingIndices

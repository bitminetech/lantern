import LanternProofs.ProcessBuilderExitRequest.Access
import LanternProofs.X86_64.ProcessBuilderExitRequest.Extra

namespace Lantern.Proofs.X86_64.ProcessBuilderExitRequest

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.ProcessBuilderExitRequest
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.ProcessBuilderExitRequest
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {pos acc : Nat}

def advanceLog (e : Env) (_a : Args) (_idx : Nat) : Log := [
    entry e 55 i55,
    entry e 59 i59,
    entry e 63 i63,
    entry e 67 i67]

def advanceData (_e : Env) (_a : Args) (_idx : Nat) : List DataAccess := [
    ]


theorem runAdvance (ha : admitted e m a) (_he : Entry m a)
    (hp : permitted a (.advance idx))
    (_orig : s.mem.read = m)
    (h : Ready e a s 55)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (a.request))
    (grdx : s.regs.get .rdx = addr (a.config))
    (grcx : s.regs.get .rcx = addr (a.size - idx))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (record a idx))
    (gr10 : s.regs.get .r10 = addr (idx)) :
    ∃ t, Ready e a t 20 ∧
      Segment e s t (advanceLog e a idx) (advanceData e a idx) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr (a.request) ∧
      t.regs.get .rdx = addr (a.config) ∧
      t.regs.get .rcx = addr (a.size-(idx+1)) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (record a (idx+1)) ∧
      t.regs.get .r10 = addr ((idx+1)) := by
  let s55 := s
  have h55 : Ready e a s55 55 := h
  have b55 : s55.mem.read = s.mem.read := rfl
  have hi : idx < a.size := hp
  generalize st55 : step i55 s55 = s59
  obtain ⟨pc55,l55,df55,m55,d55,r55⟩ := exec55 h55.live st55.symm
  have p55 := single ha h55 i55 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st55.symm (xs:=[]) rfl
  have h59 : Ready e a s59 59 := h55.move pc55 l55 df55 m55 .r9 (by simp [sysvCalleeSaved])
    r55 (by rw [r55 _ (by decide)];exact h55.slot)
  have x55 : s59.regs.get .r9 = addr (record a idx+96) := by rw [d55,gr9];exact (plusAddr _ 96 _ rfl)
  have b59 : s59.mem.read = s.mem.read := by rw [m55]
  generalize st59 : step i59 s59 = s63
  obtain ⟨pc59,l59,df59,m59,d59,r59⟩ := exec59 h59.live st59.symm
  have p59 := single ha h59 i59 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st59.symm (xs:=[]) rfl
  have h63 : Ready e a s63 63 := h59.move pc59 l59 df59 m59 .r10 (by simp [sysvCalleeSaved])
    r59 (by rw [r59 _ (by decide)];exact h59.slot)
  have x59 : s63.regs.get .r10 = addr (idx+1) := by rw [d59,r55 .r10 (by decide),gr10];exact (plusAddr _ 1 _ rfl)
  have b63 : s63.mem.read = s.mem.read := by rw [m59];exact b59
  generalize st63 : step i63 s63 = s67
  obtain ⟨pc63,l63,df63,m63,d63,r63⟩ := exec63 h63.live st63.symm
  have p63 := single ha h63 i63 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st63.symm (xs:=[]) rfl
  have h67 : Ready e a s67 67 := h63.move pc63 l63 df63 m63 .rcx (by simp [sysvCalleeSaved])
    r63 (by rw [r63 _ (by decide)];exact h63.slot)
  have x63 : s67.regs.get .rcx = addr (a.size-(idx+1)) := by rw [d63,r59 .rcx (by decide),r55 .rcx (by decide),grcx,decLeft hi]
  have b67 : s67.mem.read = s.mem.read := by rw [m63];exact b63
  obtain ⟨s69,h69,p67,m67,r67⟩ := back67 ha h67
  have b69 : s69.mem.read = s.mem.read := by rw [m67];exact b67
  exact ⟨_,
    h69,
    (((p55.join p59).join p63).join p67),
    b69,
    (by rw [r67, r63 .rdi (by decide), r59 .rdi (by decide), r55 .rdi (by decide), grdi]),
    (by rw [r67, r63 .rsi (by decide), r59 .rsi (by decide), r55 .rsi (by decide), grsi]),
    (by rw [r67, r63 .rdx (by decide), r59 .rdx (by decide), r55 .rdx (by decide), grdx]),
    (by rw [r67, x63]),
    (by rw [r67, r63 .r8 (by decide), r59 .r8 (by decide), r55 .r8 (by decide), gr8]),
    (by rw [r67,r63 .r9 (by decide),r59 .r9 (by decide),x55];apply congrArg addr;unfold record;omega),
    (by rw [r67, r63 .r10 (by decide), x59])⟩

end Lantern.Proofs.X86_64.ProcessBuilderExitRequest

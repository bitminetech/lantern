import LanternProofs.InactivityArithmetic
import LanternProofs.InactivityFold
import LanternProofs.X86_64.ProcessInactivityUpdates.Branches

namespace Lantern.Proofs.X86_64.ProcessInactivityUpdates

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.ProcessInactivityUpdates
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.ProcessInactivityUpdates
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
open EthLib.Consensus (hasFlag)
def nextLog (e : Env) (_a : Args) : Log := [
    entry e 235 i235,
    entry e 242 i242,
    entry e 246 i246,
    entry e 250 i250,
    entry e 254 i254]

def nextData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runNext (ha : admitted e m a) (_he : Entry m a)
    (hi : idx < a.validators)
    (h : Ready e a s 235)
    (grdi : s.regs.get .rdi = addr (source a idx))
    (grsi : s.regs.get .rsi = addr (biasPtr a))
    (grdx : s.regs.get .rdx = addr (recovery a))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr8 : s.regs.get .r8 = addr (current a))
    (gr9 : s.regs.get .r9 = addr (atFlag a idx))
    (gr10 : s.regs.get .r10 = addr (dest a idx))
    (gr11 : s.regs.get .r11 = addr (a.validators - idx)) :
    ∃ t, Ready e a t 120 ∧
      Segment e s t (nextLog e a) (nextData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (source a (idx+1)) ∧
      t.regs.get .rsi = addr (biasPtr a) ∧
      t.regs.get .rdx = addr (recovery a) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .r8 = addr (current a) ∧
      t.regs.get .r9 = addr (atFlag a (idx+1)) ∧
      t.regs.get .r10 = addr (dest a (idx+1)) ∧
      t.regs.get .r11 = addr (a.validators-(idx+1)) := by
  let s235 := s
  have h235 : Ready e a s235 235 := h
  have b235 : s235.mem.read = s.mem.read := rfl
  generalize st235 : step i235 s235 = s242
  obtain ⟨pc235,l235,df235,m235,d235,r235⟩ := exec235 h235.live st235.symm
  have p235 := single ha h235 i235 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st235.symm (xs:=[]) rfl
  have h242 : Ready e a s242 242 := h235.move pc235 l235 df235 m235 .rdi (by simp [sysvCalleeSaved])
    r235 (by rw [r235 _ (by decide)];exact h235.slot)
  have x235 : s242.regs.get .rdi = addr (source a (idx+1)) := by rw [d235,grdi];exact sourceNext a idx
  have b242 : s242.mem.read = s.mem.read := by rw [m235]
  generalize st242 : step i242 s242 = s246
  obtain ⟨pc242,l242,df242,m242,d242,r242⟩ := exec242 h242.live st242.symm
  have p242 := single ha h242 i242 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st242.symm (xs:=[]) rfl
  have h246 : Ready e a s246 246 := h242.move pc242 l242 df242 m242 .r9 (by simp [sysvCalleeSaved])
    r242 (by rw [r242 _ (by decide)];exact h242.slot)
  have x242 : s246.regs.get .r9 = addr (atFlag a (idx+1)) := by rw [d242,r235 .r9 (by decide),gr9];exact flagNext a idx
  have b246 : s246.mem.read = s.mem.read := by rw [m242];exact b242
  generalize st246 : step i246 s246 = s250
  obtain ⟨pc246,l246,df246,m246,d246,r246⟩ := exec246 h246.live st246.symm
  have p246 := single ha h246 i246 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st246.symm (xs:=[]) rfl
  have h250 : Ready e a s250 250 := h246.move pc246 l246 df246 m246 .r10 (by simp [sysvCalleeSaved])
    r246 (by rw [r246 _ (by decide)];exact h246.slot)
  have x246 : s250.regs.get .r10 = addr (dest a (idx+1)) := by rw [d246,r242 .r10 (by decide),r235 .r10 (by decide),gr10];exact destNext a idx
  have b250 : s250.mem.read = s.mem.read := by rw [m246];exact b246
  generalize st250 : step i250 s250 = s254
  obtain ⟨pc250,l250,df250,m250,d250,r250⟩ := exec250 h250.live st250.symm
  have p250 := single ha h250 i250 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st250.symm (xs:=[]) rfl
  have h254 : Ready e a s254 254 := h250.move pc250 l250 df250 m250 .r11 (by simp [sysvCalleeSaved])
    r250 (by rw [r250 _ (by decide)];exact h250.slot)
  have x250 : s254.regs.get .r11 = addr (a.validators-(idx+1)) := by rw [d250,r246 .r11 (by decide),r242 .r11 (by decide),r235 .r11 (by decide),gr11,decLeft hi]
  have b254 : s254.mem.read = s.mem.read := by rw [m250];exact b250
  obtain ⟨s259,h259,p254,m254,r254⟩ := back254 ha h254
  have b259 : s259.mem.read = s.mem.read := by rw [m254];exact b254
  exact ⟨_,
    h259,
    ((((p235.join p242).join p246).join p250).join p254),
    b259,
    (by rw [r254, r250 .rdi (by decide), r246 .rdi (by decide), r242 .rdi (by decide), x235]),
    (by rw [r254, r250 .rsi (by decide), r246 .rsi (by decide), r242 .rsi (by decide), r235 .rsi (by decide), grsi]),
    (by rw [r254, r250 .rdx (by decide), r246 .rdx (by decide), r242 .rdx (by decide), r235 .rdx (by decide), grdx]),
    (by rw [r254, r250 .rcx (by decide), r246 .rcx (by decide), r242 .rcx (by decide), r235 .rcx (by decide), grcx]),
    (by rw [r254, r250 .r8 (by decide), r246 .r8 (by decide), r242 .r8 (by decide), r235 .r8 (by decide), gr8]),
    (by rw [r254, r250 .r9 (by decide), r246 .r9 (by decide), x242]),
    (by rw [r254, r250 .r10 (by decide), x246]),
    (by rw [r254, x250])⟩

end Lantern.Proofs.X86_64.ProcessInactivityUpdates

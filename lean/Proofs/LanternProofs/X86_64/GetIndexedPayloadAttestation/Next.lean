import LanternProofs.PayloadIndexArithmetic
import LanternProofs.X86_64.GetIndexedPayloadAttestation.CpuLemmas

namespace Lantern.Proofs.X86_64.GetIndexedPayloadAttestation

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetIndexedPayloadAttestation
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.GetIndexedPayloadAttestation
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.GetPtc (count width slotsPerEpoch)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {j : Nat}
def nextLog (e : Env) (_a : Args) (_j : Nat) (_k : Nat) : Log := [
    entry e 139 i139,
    entry e 143 i143,
    entry e 146 i146,
    entry e 150 i150]

def nextData (_e : Env) (_a : Args) (_j : Nat) (_k : Nat) : List DataAccess := [
    ]


theorem runNext (ha : admitted e m a) (he : Entry m a)
    (hj : j < groups a.preset)
    (hk : k < bits a.preset)
    (h : Ready e a s 139)
    (grdi : s.regs.get .rdi = addr (seat a (pos a j k)))
    (grsi : s.regs.get .rsi = addr (maskAddr a j))
    (grdx : s.regs.get .rdx = addr (cell a (selected a (pos a j k+1)).length))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr10 : s.regs.get .r10 = addr (groups a.preset - j))
    (gr8 : s.regs.get .r8 = addr (mask a j k))
    (gr9 : s.regs.get .r9 = addr (bits a.preset - k)) :
    ∃ t, Ready e a t (if k+1 < bits a.preset then 117 else 152) ∧
      Segment e s t (nextLog e a j k) (nextData e a j k) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (seat a (pos a j k+1)) ∧
      t.regs.get .rsi = addr (maskAddr a j) ∧
      t.regs.get .rdx = addr (cell a (selected a (pos a j k+1)).length) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .r10 = addr (groups a.preset - j) ∧
      t.regs.get .r8 = addr (mask a j (k+1)) ∧
      t.regs.get .r9 = addr (bits a.preset-(k+1)) := by
  let s139 := s
  have h139 : Ready e a s139 139 := h
  have b139 : s139.mem.read = s.mem.read := rfl
  generalize st139 : step i139 s139 = s143
  obtain ⟨pc139,l139,df139,m139,d139,r139⟩ := exec139 h139.live st139.symm
  have p139 := single ha h139 i139 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st139.symm (xs:=[]) rfl
  have h143 : Ready e a s143 143 := h139.move pc139 l139 df139 m139 .rdi (by simp [sysvCalleeSaved])
    r139 (by rw [r139 _ (by decide)];exact h139.slot)
  have x139 : s143.regs.get .rdi = addr (seat a (pos a j k+1)) := by rw [d139,grdi];exact plusAddr _ 8 _ (by unfold seat;omega)
  have b143 : s143.mem.read = s.mem.read := by rw [m139]
  generalize st143 : step i143 s143 = s146
  obtain ⟨pc143,l143,df143,m143,d143,r143⟩ := exec143 h143.live st143.symm
  have p143 := single ha h143 i143 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st143.symm (xs:=[]) rfl
  have h146 : Ready e a s146 146 := h143.move pc143 l143 df143 m143 .r8 (by simp [sysvCalleeSaved])
    r143 (by rw [r143 _ (by decide)];exact h143.slot)
  have x143 : s146.regs.get .r8 = addr (mask a j (k+1)) := by rw [d143,r139 .r8 (by decide),gr8];exact shiftMask he hj k
  have b146 : s146.mem.read = s.mem.read := by rw [m143];exact b143
  generalize st146 : step i146 s146 = s150
  obtain ⟨pc146,l146,df146,m146,zf146,d146,r146⟩ := exec146 h146.live st146.symm
  have p146 := single ha h146 i146 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st146.symm (xs:=[]) rfl
  have h150 : Ready e a s150 150 := h146.move pc146 l146 df146 m146 .r9 (by simp [sysvCalleeSaved])
    r146 (by rw [r146 _ (by decide)];exact h146.slot)
  have x146 : s150.regs.get .r9 = addr (bits a.preset-(k+1)) := by rw [d146,r143 .r9 (by decide),r139 .r9 (by decide),gr9,decLeft hk]
  have b150 : s150.mem.read = s.mem.read := by rw [m146];exact b146
  obtain ⟨s152,h152,p150,m150,r150⟩ := branch150 ha h150 (k+1 < bits a.preset) (by
      simp only [Cc.eval,zf146];rw [← d146,x146];rw [Bool.not_eq_true',beq_eq_false_iff_ne];exact nonzero hk (by cases a.preset <;> decide))
  have b152 : s152.mem.read = s.mem.read := by rw [m150];exact b150
  exact ⟨_,
    h152,
    (((p139.join p143).join p146).join p150),
    b152,
    (by rw [r150, r146 .rdi (by decide), r143 .rdi (by decide), x139]),
    (by rw [r150, r146 .rsi (by decide), r143 .rsi (by decide), r139 .rsi (by decide), grsi]),
    (by rw [r150, r146 .rdx (by decide), r143 .rdx (by decide), r139 .rdx (by decide), grdx]),
    (by rw [r150, r146 .rcx (by decide), r143 .rcx (by decide), r139 .rcx (by decide), grcx]),
    (by rw [r150, r146 .r10 (by decide), r143 .r10 (by decide), r139 .r10 (by decide), gr10]),
    (by rw [r150, r146 .r8 (by decide), x143]),
    (by rw [r150, x146])⟩

end Lantern.Proofs.X86_64.GetIndexedPayloadAttestation

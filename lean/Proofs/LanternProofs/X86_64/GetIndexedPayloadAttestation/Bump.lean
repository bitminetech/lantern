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
def bumpLog (e : Env) (_a : Args) (_j : Nat) : Log := [
    entry e 152 i152,
    entry e 156 i156,
    entry e 160 i160]

def bumpData (_e : Env) (_a : Args) (_j : Nat) : List DataAccess := [
    ]


theorem runBump (ha : admitted e m a) (_he : Entry m a)
    (hj : j < groups a.preset)
    (h : Ready e a s 152)
    (grdi : s.regs.get .rdi = addr (seat a (pos a (j+1) 0)))
    (grsi : s.regs.get .rsi = addr (maskAddr a j))
    (grdx : s.regs.get .rdx = addr (cell a (selected a (pos a (j+1) 0)).length))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr10 : s.regs.get .r10 = addr (groups a.preset - j)) :
    ∃ t, Ready e a t (if j+1 < groups a.preset then 108 else 162) ∧
      Segment e s t (bumpLog e a j) (bumpData e a j) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (seat a (pos a (j+1) 0)) ∧
      t.regs.get .rsi = addr (maskAddr a (j+1)) ∧
      t.regs.get .rdx = addr (cell a (selected a (pos a (j+1) 0)).length) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .r10 = addr (groups a.preset-(j+1)) := by
  let s152 := s
  have h152 : Ready e a s152 152 := h
  have b152 : s152.mem.read = s.mem.read := rfl
  generalize st152 : step i152 s152 = s156
  obtain ⟨pc152,l152,df152,m152,d152,r152⟩ := exec152 h152.live st152.symm
  have p152 := single ha h152 i152 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st152.symm (xs:=[]) rfl
  have h156 : Ready e a s156 156 := h152.move pc152 l152 df152 m152 .rsi (by simp [sysvCalleeSaved])
    r152 (by rw [r152 _ (by decide)];exact h152.slot)
  have x152 : s156.regs.get .rsi = addr (maskAddr a (j+1)) := by rw [d152,grsi];exact plusAddr _ 8 _ (by unfold maskAddr;omega)
  have b156 : s156.mem.read = s.mem.read := by rw [m152]
  generalize st156 : step i156 s156 = s160
  obtain ⟨pc156,l156,df156,m156,zf156,d156,r156⟩ := exec156 h156.live st156.symm
  have p156 := single ha h156 i156 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st156.symm (xs:=[]) rfl
  have h160 : Ready e a s160 160 := h156.move pc156 l156 df156 m156 .r10 (by simp [sysvCalleeSaved])
    r156 (by rw [r156 _ (by decide)];exact h156.slot)
  have x156 : s160.regs.get .r10 = addr (groups a.preset-(j+1)) := by rw [d156,r152 .r10 (by decide),gr10,decLeft hj]
  have b160 : s160.mem.read = s.mem.read := by rw [m156];exact b156
  obtain ⟨s162,h162,p160,m160,r160⟩ := branch160 ha h160 (j+1 < groups a.preset) (by
      simp only [Cc.eval,zf156];rw [← d156,x156];rw [Bool.not_eq_true',beq_eq_false_iff_ne];exact nonzero hj (by cases a.preset <;> decide))
  have b162 : s162.mem.read = s.mem.read := by rw [m160];exact b160
  exact ⟨_,
    h162,
    ((p152.join p156).join p160),
    b162,
    (by rw [r160, r156 .rdi (by decide), r152 .rdi (by decide), grdi]),
    (by rw [r160, r156 .rsi (by decide), x152]),
    (by rw [r160, r156 .rdx (by decide), r152 .rdx (by decide), grdx]),
    (by rw [r160, r156 .rcx (by decide), r152 .rcx (by decide), grcx]),
    (by rw [r160, x156])⟩

end Lantern.Proofs.X86_64.GetIndexedPayloadAttestation

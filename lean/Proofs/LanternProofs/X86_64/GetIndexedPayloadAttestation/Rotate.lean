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
def rotateLog (e : Env) (_a : Args) (_idx : Nat) : Log := [
    entry e 227 i227,
    entry e 231 i231,
    entry e 235 i235,
    entry e 239 i239]

def rotateData (_e : Env) (_a : Args) (_idx : Nat) : List DataAccess := [
    ]


theorem runRotate (ha : admitted e m a) (_he : Entry m a)
    (hi : idx < 6)
    (h : Ready e a s 227)
    (grdi : s.regs.get .rdi = addr (a.out+168))
    (grsi : s.regs.get .rsi = addr (payloadAddr a (3 * idx)))
    (grdx : s.regs.get .rdx = addr (dest a (3 * idx)))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr10 : s.regs.get .r10 = addr (6 - idx)) :
    ∃ t, Ready e a t (if idx+1 < 6 then 205 else 241) ∧
      Segment e s t (rotateLog e a idx) (rotateData e a idx) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.out+168) ∧
      t.regs.get .rsi = addr (payloadAddr a (3*(idx+1))) ∧
      t.regs.get .rdx = addr (dest a (3*(idx+1))) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .r10 = addr (6-(idx+1)) := by
  let s227 := s
  have h227 : Ready e a s227 227 := h
  have b227 : s227.mem.read = s.mem.read := rfl
  generalize st227 : step i227 s227 = s231
  obtain ⟨pc227,l227,df227,m227,d227,r227⟩ := exec227 h227.live st227.symm
  have p227 := single ha h227 i227 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st227.symm (xs:=[]) rfl
  have h231 : Ready e a s231 231 := h227.move pc227 l227 df227 m227 .rsi (by simp [sysvCalleeSaved])
    r227 (by rw [r227 _ (by decide)];exact h227.slot)
  have x227 : s231.regs.get .rsi = addr (payloadAddr a (3*(idx+1))) := by rw [d227,grsi];exact plusAddr _ 24 _ (by unfold payloadAddr;omega)
  have b231 : s231.mem.read = s.mem.read := by rw [m227]
  generalize st231 : step i231 s231 = s235
  obtain ⟨pc231,l231,df231,m231,d231,r231⟩ := exec231 h231.live st231.symm
  have p231 := single ha h231 i231 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st231.symm (xs:=[]) rfl
  have h235 : Ready e a s235 235 := h231.move pc231 l231 df231 m231 .rdx (by simp [sysvCalleeSaved])
    r231 (by rw [r231 _ (by decide)];exact h231.slot)
  have x231 : s235.regs.get .rdx = addr (dest a (3*(idx+1))) := by rw [d231,r227 .rdx (by decide),grdx];exact plusAddr _ 24 _ (by unfold dest;omega)
  have b235 : s235.mem.read = s.mem.read := by rw [m231];exact b231
  generalize st235 : step i235 s235 = s239
  obtain ⟨pc235,l235,df235,m235,zf235,d235,r235⟩ := exec235 h235.live st235.symm
  have p235 := single ha h235 i235 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st235.symm (xs:=[]) rfl
  have h239 : Ready e a s239 239 := h235.move pc235 l235 df235 m235 .r10 (by simp [sysvCalleeSaved])
    r235 (by rw [r235 _ (by decide)];exact h235.slot)
  have x235 : s239.regs.get .r10 = addr (6-(idx+1)) := by rw [d235,r231 .r10 (by decide),r227 .r10 (by decide),gr10,decLeft hi]
  have b239 : s239.mem.read = s.mem.read := by rw [m235];exact b235
  obtain ⟨s241,h241,p239,m239,r239⟩ := branch239 ha h239 (idx+1 < 6) (by
      simp only [Cc.eval,zf235];rw [← d235,x235];rw [Bool.not_eq_true',beq_eq_false_iff_ne];exact nonzero hi (by decide))
  have b241 : s241.mem.read = s.mem.read := by rw [m239];exact b239
  exact ⟨_,
    h241,
    (((p227.join p231).join p235).join p239),
    b241,
    (by rw [r239, r235 .rdi (by decide), r231 .rdi (by decide), r227 .rdi (by decide), grdi]),
    (by rw [r239, r235 .rsi (by decide), r231 .rsi (by decide), x227]),
    (by rw [r239, r235 .rdx (by decide), x231]),
    (by rw [r239, r235 .rcx (by decide), r231 .rcx (by decide), r227 .rcx (by decide), grcx]),
    (by rw [r239, x235])⟩

end Lantern.Proofs.X86_64.GetIndexedPayloadAttestation

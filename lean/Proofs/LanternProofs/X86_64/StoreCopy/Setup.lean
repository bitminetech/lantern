import LanternProofs.StoreResizeArithmetic
import LanternProofs.X86_64.StoreCopy.CpuLemmas

namespace Lantern.Proofs.X86_64.StoreCopy

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.StoreCopy
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.StoreCopy
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.StoreSize (nodeStride)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {j : Nat}
def setupLog (e : Env) (_a : Args) : Log := [
    entry e 96 i96,
    entry e 99 i99,
    entry e 103 i103,
    entry e 106 i106,
    entry e 110 i110]

def setupData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runSetup (ha : admitted e m a) (_he : Entry m a)
    (h : Ready e a s 96)
    (gr9 : s.regs.get .r9 = addr (a.store))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr10 : s.regs.get .r10 = addr (a.validators))
    (gr11 : s.regs.get .r11 = addr (offsetOf a)) :
    ∃ t, Ready e a t 115 ∧
      Segment e s t (setupLog e a) (setupData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .r9 = addr (a.store) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r10 = addr (a.validators) ∧
      t.regs.get .r11 = addr (offsetOf a) ∧
      t.regs.get .rdi = addr (a.out+8) ∧
      t.regs.get .rsi = addr (a.store+8) ∧
      t.regs.get .rcx = addr (2216) := by
  let s96 := s
  have h96 : Ready e a s96 96 := h
  have b96 : s96.mem.read = s.mem.read := rfl
  generalize st96 : step i96 s96 = s99
  obtain ⟨pc96,l96,df96,m96,d96,r96⟩ := exec96 h96.live st96.symm
  have p96 := single ha h96 i96 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st96.symm (xs:=[]) rfl
  have h99 : Ready e a s99 99 := h96.move pc96 l96 df96 m96 .rsi (by simp [sysvCalleeSaved])
    r96 (by rw [r96 _ (by decide)];exact h96.slot)
  have x96 : s99.regs.get .rsi = addr (a.store) := by rw [d96,gr9]
  have b99 : s99.mem.read = s.mem.read := by rw [m96]
  generalize st99 : step i99 s99 = s103
  obtain ⟨pc99,l99,df99,m99,d99,r99⟩ := exec99 h99.live st99.symm
  have p99 := single ha h99 i99 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st99.symm (xs:=[]) rfl
  have h103 : Ready e a s103 103 := h99.move pc99 l99 df99 m99 .rsi (by simp [sysvCalleeSaved])
    r99 (by rw [r99 _ (by decide)];exact h99.slot)
  have x99 : s103.regs.get .rsi = addr (a.store+8) := by rw [d99,x96];exact plusAddr _ 8 _ rfl
  have b103 : s103.mem.read = s.mem.read := by rw [m99];exact b99
  generalize st103 : step i103 s103 = s106
  obtain ⟨pc103,l103,df103,m103,d103,r103⟩ := exec103 h103.live st103.symm
  have p103 := single ha h103 i103 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st103.symm (xs:=[]) rfl
  have h106 : Ready e a s106 106 := h103.move pc103 l103 df103 m103 .rdi (by simp [sysvCalleeSaved])
    r103 (by rw [r103 _ (by decide)];exact h103.slot)
  have x103 : s106.regs.get .rdi = addr (a.out) := by rw [d103,r99 .r8 (by decide),r96 .r8 (by decide),gr8]
  have b106 : s106.mem.read = s.mem.read := by rw [m103];exact b103
  generalize st106 : step i106 s106 = s110
  obtain ⟨pc106,l106,df106,m106,d106,r106⟩ := exec106 h106.live st106.symm
  have p106 := single ha h106 i106 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st106.symm (xs:=[]) rfl
  have h110 : Ready e a s110 110 := h106.move pc106 l106 df106 m106 .rdi (by simp [sysvCalleeSaved])
    r106 (by rw [r106 _ (by decide)];exact h106.slot)
  have x106 : s110.regs.get .rdi = addr (a.out+8) := by rw [d106,x103];exact plusAddr _ 8 _ rfl
  have b110 : s110.mem.read = s.mem.read := by rw [m106];exact b106
  generalize st110 : step i110 s110 = s115
  obtain ⟨pc110,l110,df110,m110,d110,r110⟩ := exec110 h110.live st110.symm
  have p110 := single ha h110 i110 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st110.symm (xs:=[]) rfl
  have h115 : Ready e a s115 115 := h110.move pc110 l110 df110 m110 .rcx (by simp [sysvCalleeSaved])
    r110 (by rw [r110 _ (by decide)];exact h110.slot)
  have x110 : s115.regs.get .rcx = addr (2216) := by exact d110
  have b115 : s115.mem.read = s.mem.read := by rw [m110];exact b110
  exact ⟨_,
    h115,
    ((((p96.join p99).join p103).join p106).join p110),
    b115,
    (by rw [r110 .r9 (by decide), r106 .r9 (by decide), r103 .r9 (by decide), r99 .r9 (by decide), r96 .r9 (by decide), gr9]),
    (by rw [r110 .r8 (by decide), r106 .r8 (by decide), r103 .r8 (by decide), r99 .r8 (by decide), r96 .r8 (by decide), gr8]),
    (by rw [r110 .r10 (by decide), r106 .r10 (by decide), r103 .r10 (by decide), r99 .r10 (by decide), r96 .r10 (by decide), gr10]),
    (by rw [r110 .r11 (by decide), r106 .r11 (by decide), r103 .r11 (by decide), r99 .r11 (by decide), r96 .r11 (by decide), gr11]),
    (by rw [r110 .rdi (by decide), x106]),
    (by rw [r110 .rsi (by decide), r106 .rsi (by decide), r103 .rsi (by decide), x99]),
    x110⟩

end Lantern.Proofs.X86_64.StoreCopy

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

def mask3Log (e : Env) (_a : Args) : Log := [
    entry e 319 i319,
    entry e 322 i322,
    entry e 326 i326,
    entry e 330 i330]

def mask3Data (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runMask3 (ha : admitted e m a) (_he : Entry m a)
    (h : Ready e a s 319)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (src))
    (grdx : s.regs.get .rdx = addr (pick a))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (current a))
    (gr10 : s.regs.get .r10 = addr (bits a))
    (gr11 : s.regs.get .r11 = addr (header a)) :
    ∃ t, Ready e a t (if (bits a &&& 3) ≠ 3 then 358 else 332) ∧
      Segment e s t (mask3Log e a) (mask3Data e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr (src) ∧
      t.regs.get .rdx = addr (pick a) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (current a) ∧
      t.regs.get .r10 = addr (bits a) ∧
      t.regs.get .r11 = addr (header a) := by
  let s319 := s
  have h319 : Ready e a s319 319 := h
  have b319 : s319.mem.read = s.mem.read := rfl
  generalize st319 : step i319 s319 = s322
  obtain ⟨pc319,l319,df319,m319,d319,r319⟩ := exec319 h319.live st319.symm
  have p319 := single ha h319 i319 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st319.symm (xs:=[]) rfl
  have h322 : Ready e a s322 322 := h319.move pc319 l319 df319 m319 .rax (by simp [sysvCalleeSaved])
    r319 (by rw [r319 _ (by decide)];exact h319.slot)
  have x319 : s322.regs.get .rax = addr (bits a) := by rw [d319,gr10]
  have b322 : s322.mem.read = s.mem.read := by rw [m319]
  generalize st322 : step i322 s322 = s326
  obtain ⟨pc322,l322,df322,m322,d322,r322⟩ := exec322 h322.live st322.symm
  have p322 := single ha h322 i322 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st322.symm (xs:=[]) rfl
  have h326 : Ready e a s326 326 := h322.move pc322 l322 df322 m322 .rax (by simp [sysvCalleeSaved])
    r322 (by rw [r322 _ (by decide)];exact h322.slot)
  have x322 : s326.regs.get .rax = addr (bits a &&& 3) := by rw [d322,x319];exact andAddr (bits a) 3
  have b326 : s326.mem.read = s.mem.read := by rw [m322];exact b322
  generalize st326 : step i326 s326 = s330
  obtain ⟨pc326,l326,df326,m326,cf326,zf326,r326⟩ := exec326 h326.live st326.symm
  have p326 := single ha h326 i326 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st326.symm (xs:=[]) rfl
  have h330 : Ready e a s330 330 := h326.store pc326 l326 df326 r326 (by unfold Frame;rw [m326];exact h326.frame) rfl
  have b330 : s330.mem.read = s.mem.read := by rw [m326];exact b326
  obtain ⟨s332,h332,p330,m330,r330⟩ := branch330 ha h330 ((bits a &&& 3) ≠ 3) (by
      simp only [Cc.eval,zf326];rw [x322];exact notEq (show (bits a &&& 3) < 2^64 by exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)) (show 3 < 2^64 by decide))
  have b332 : s332.mem.read = s.mem.read := by rw [m330];exact b330
  exact ⟨_,
    h332,
    (((p319.join p322).join p326).join p330),
    b332,
    (by rw [r330, r326, r322 .rdi (by decide), r319 .rdi (by decide), grdi]),
    (by rw [r330, r326, r322 .rsi (by decide), r319 .rsi (by decide), grsi]),
    (by rw [r330, r326, r322 .rdx (by decide), r319 .rdx (by decide), grdx]),
    (by rw [r330, r326, r322 .r8 (by decide), r319 .r8 (by decide), gr8]),
    (by rw [r330, r326, r322 .r9 (by decide), r319 .r9 (by decide), gr9]),
    (by rw [r330, r326, r322 .r10 (by decide), r319 .r10 (by decide), gr10]),
    (by rw [r330, r326, r322 .r11 (by decide), r319 .r11 (by decide), gr11])⟩

end Lantern.Proofs.X86_64.WeighJustificationAndFinalization

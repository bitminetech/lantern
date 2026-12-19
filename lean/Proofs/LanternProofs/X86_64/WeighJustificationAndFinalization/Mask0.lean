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

def mask0Log (e : Env) (_a : Args) : Log := [
    entry e 202 i202,
    entry e 205 i205,
    entry e 209 i209,
    entry e 213 i213]

def mask0Data (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runMask0 (ha : admitted e m a) (_he : Entry m a)
    (h : Ready e a s 202)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (src))
    (grdx : s.regs.get .rdx = addr (pick a))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (current a))
    (gr10 : s.regs.get .r10 = addr (bits a))
    (gr11 : s.regs.get .r11 = addr (header a)) :
    ∃ t, Ready e a t (if (bits a &&& 14) ≠ 14 then 241 else 215) ∧
      Segment e s t (mask0Log e a) (mask0Data e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr (src) ∧
      t.regs.get .rdx = addr (pick a) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (current a) ∧
      t.regs.get .r10 = addr (bits a) ∧
      t.regs.get .r11 = addr (header a) := by
  let s202 := s
  have h202 : Ready e a s202 202 := h
  have b202 : s202.mem.read = s.mem.read := rfl
  generalize st202 : step i202 s202 = s205
  obtain ⟨pc202,l202,df202,m202,d202,r202⟩ := exec202 h202.live st202.symm
  have p202 := single ha h202 i202 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st202.symm (xs:=[]) rfl
  have h205 : Ready e a s205 205 := h202.move pc202 l202 df202 m202 .rax (by simp [sysvCalleeSaved])
    r202 (by rw [r202 _ (by decide)];exact h202.slot)
  have x202 : s205.regs.get .rax = addr (bits a) := by rw [d202,gr10]
  have b205 : s205.mem.read = s.mem.read := by rw [m202]
  generalize st205 : step i205 s205 = s209
  obtain ⟨pc205,l205,df205,m205,d205,r205⟩ := exec205 h205.live st205.symm
  have p205 := single ha h205 i205 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st205.symm (xs:=[]) rfl
  have h209 : Ready e a s209 209 := h205.move pc205 l205 df205 m205 .rax (by simp [sysvCalleeSaved])
    r205 (by rw [r205 _ (by decide)];exact h205.slot)
  have x205 : s209.regs.get .rax = addr (bits a &&& 14) := by rw [d205,x202];exact andAddr (bits a) 14
  have b209 : s209.mem.read = s.mem.read := by rw [m205];exact b205
  generalize st209 : step i209 s209 = s213
  obtain ⟨pc209,l209,df209,m209,cf209,zf209,r209⟩ := exec209 h209.live st209.symm
  have p209 := single ha h209 i209 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st209.symm (xs:=[]) rfl
  have h213 : Ready e a s213 213 := h209.store pc209 l209 df209 r209 (by unfold Frame;rw [m209];exact h209.frame) rfl
  have b213 : s213.mem.read = s.mem.read := by rw [m209];exact b209
  obtain ⟨s215,h215,p213,m213,r213⟩ := branch213 ha h213 ((bits a &&& 14) ≠ 14) (by
      simp only [Cc.eval,zf209];rw [x205];exact notEq (show (bits a &&& 14) < 2^64 by exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)) (show 14 < 2^64 by decide))
  have b215 : s215.mem.read = s.mem.read := by rw [m213];exact b213
  exact ⟨_,
    h215,
    (((p202.join p205).join p209).join p213),
    b215,
    (by rw [r213, r209, r205 .rdi (by decide), r202 .rdi (by decide), grdi]),
    (by rw [r213, r209, r205 .rsi (by decide), r202 .rsi (by decide), grsi]),
    (by rw [r213, r209, r205 .rdx (by decide), r202 .rdx (by decide), grdx]),
    (by rw [r213, r209, r205 .r8 (by decide), r202 .r8 (by decide), gr8]),
    (by rw [r213, r209, r205 .r9 (by decide), r202 .r9 (by decide), gr9]),
    (by rw [r213, r209, r205 .r10 (by decide), r202 .r10 (by decide), gr10]),
    (by rw [r213, r209, r205 .r11 (by decide), r202 .r11 (by decide), gr11])⟩

end Lantern.Proofs.X86_64.WeighJustificationAndFinalization

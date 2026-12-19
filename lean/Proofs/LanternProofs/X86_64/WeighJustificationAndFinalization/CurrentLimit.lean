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

def currentlimitLog (e : Env) (a : Args) : Log := [
    entry e 175 (i175 a.preset),
    entry e 181 i181]

def currentlimitData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runCurrentLimit (ha : admitted e m a) (_he : Entry m a)
    (h : Ready e a s 175)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (current a))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (current a))
    (gr10 : s.regs.get .r10 = addr (before a))
    (gr11 : s.regs.get .r11 = addr (header a))
    (grax : s.regs.get .rax = addr (firstSlot a (current a))) :
    ∃ t, Ready e a t (if 2^64 ≤ firstSlot a (current a)+history a then 558 else 187) ∧
      Segment e s t (currentlimitLog e a) (currentlimitData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rdx = addr (current a) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (current a) ∧
      t.regs.get .r10 = addr (before a) ∧
      t.regs.get .r11 = addr (header a) := by
  let s175 := s
  have h175 : Ready e a s175 175 := h
  have b175 : s175.mem.read = s.mem.read := rfl
  generalize st175 : step (i175 a.preset) s175 = s181
  obtain ⟨pc175,l175,df175,m175,cf175,d175,r175⟩ := exec175 a.preset h175.live st175.symm
  have p175 := single ha h175 (i175 a.preset) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st175.symm (xs:=[]) rfl
  have h181 : Ready e a s181 181 := h175.move pc175 l175 df175 m175 .rax (by simp [sysvCalleeSaved])
    r175 (by rw [r175 _ (by decide)];exact h175.slot)
  have c175 : ((if a.preset = .mainnet then 8192 else 64) : Val) = addr (history a) := by unfold history;generalize a.preset = pr;cases pr <;> rfl
  have x175 : s181.regs.get .rax = addr (firstSlot a (current a)+history a) := by rw [d175,grax,c175];exact plusAddr (firstSlot a (current a)) (history a) (firstSlot a (current a)+history a) (by rfl)
  have b181 : s181.mem.read = s.mem.read := by rw [m175]
  obtain ⟨s187,h187,p181,m181,r181⟩ := branch181 ha h181 (2^64 ≤ firstSlot a (current a)+history a) (by
      simp only [Cc.eval,cf175,decide_eq_true_eq];erw [grax,c175,addrVal (firstLt (a:=a) (Nat.sub_le _ 1) (Nat.le_refl _)),addrVal (show history a < 2^64 by have := params a;omega)])
  have b187 : s187.mem.read = s.mem.read := by rw [m181];exact b181
  exact ⟨_,
    h187,
    (p175.join p181),
    b187,
    (by rw [r181, r175 .rdi (by decide), grdi]),
    (by rw [r181, r175 .rdx (by decide), grdx]),
    (by rw [r181, r175 .r8 (by decide), gr8]),
    (by rw [r181, r175 .r9 (by decide), gr9]),
    (by rw [r181, r175 .r10 (by decide), gr10]),
    (by rw [r181, r175 .r11 (by decide), gr11])⟩

end Lantern.Proofs.X86_64.WeighJustificationAndFinalization

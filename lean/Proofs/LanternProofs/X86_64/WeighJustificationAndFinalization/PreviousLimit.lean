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

def previouslimitLog (e : Env) (a : Args) : Log := [
    entry e 106 (i106 a.preset),
    entry e 112 i112]

def previouslimitData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runPreviousLimit (ha : admitted e m a) (_he : Entry m a)
    (h : Ready e a s 106)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr ((a.total.toNat+a.total.toNat)))
    (grdx : s.regs.get .rdx = addr (previous a))
    (grcx : s.regs.get .rcx = addr (a.currPtr))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (current a))
    (gr10 : s.regs.get .r10 = addr (shifted a))
    (gr11 : s.regs.get .r11 = addr (header a))
    (grax : s.regs.get .rax = addr (firstSlot a (previous a))) :
    ∃ t, Ready e a t (if 2^64 ≤ firstSlot a (previous a)+history a then 558 else 118) ∧
      Segment e s t (previouslimitLog e a) (previouslimitData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr ((a.total.toNat+a.total.toNat)) ∧
      t.regs.get .rdx = addr (previous a) ∧
      t.regs.get .rcx = addr (a.currPtr) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (current a) ∧
      t.regs.get .r10 = addr (shifted a) ∧
      t.regs.get .r11 = addr (header a) := by
  let s106 := s
  have h106 : Ready e a s106 106 := h
  have b106 : s106.mem.read = s.mem.read := rfl
  generalize st106 : step (i106 a.preset) s106 = s112
  obtain ⟨pc106,l106,df106,m106,cf106,d106,r106⟩ := exec106 a.preset h106.live st106.symm
  have p106 := single ha h106 (i106 a.preset) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st106.symm (xs:=[]) rfl
  have h112 : Ready e a s112 112 := h106.move pc106 l106 df106 m106 .rax (by simp [sysvCalleeSaved])
    r106 (by rw [r106 _ (by decide)];exact h106.slot)
  have c106 : ((if a.preset = .mainnet then 8192 else 64) : Val) = addr (history a) := by unfold history;generalize a.preset = pr;cases pr <;> rfl
  have x106 : s112.regs.get .rax = addr (firstSlot a (previous a)+history a) := by rw [d106,grax,c106];exact plusAddr (firstSlot a (previous a)) (history a) (firstSlot a (previous a)+history a) (by rfl)
  have b112 : s112.mem.read = s.mem.read := by rw [m106]
  obtain ⟨s118,h118,p112,m112,r112⟩ := branch112 ha h112 (2^64 ≤ firstSlot a (previous a)+history a) (by
      simp only [Cc.eval,cf106,decide_eq_true_eq];erw [grax,c106,addrVal (firstLt (a:=a) (Nat.le_refl _) (Nat.sub_le _ 1)),addrVal (show history a < 2^64 by have := params a;omega)])
  have b118 : s118.mem.read = s.mem.read := by rw [m112];exact b112
  exact ⟨_,
    h118,
    (p106.join p112),
    b118,
    (by rw [r112, r106 .rdi (by decide), grdi]),
    (by rw [r112, r106 .rsi (by decide), grsi]),
    (by rw [r112, r106 .rdx (by decide), grdx]),
    (by rw [r112, r106 .rcx (by decide), grcx]),
    (by rw [r112, r106 .r8 (by decide), gr8]),
    (by rw [r112, r106 .r9 (by decide), gr9]),
    (by rw [r112, r106 .r10 (by decide), gr10]),
    (by rw [r112, r106 .r11 (by decide), gr11])⟩

end Lantern.Proofs.X86_64.WeighJustificationAndFinalization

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

def tripleleftLog (e : Env) (_a : Args) : Log := [
    entry e 15 i15,
    entry e 18 i18]

def tripleleftData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runTripleLeft (ha : admitted e m a) (_he : Entry m a)
    (ok : (a.left.toNat+a.left.toNat) < 2^64)
    (h : Ready e a s 15)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (a.totalPtr))
    (grdx : s.regs.get .rdx = addr (a.left.toNat))
    (grcx : s.regs.get .rcx = addr (a.currPtr))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (grax : s.regs.get .rax = addr ((a.left.toNat+a.left.toNat))) :
    ∃ t, Ready e a t (if 2^64 ≤ (a.left.toNat+a.left.toNat)+a.left.toNat then 558 else 24) ∧
      Segment e s t (tripleleftLog e a) (tripleleftData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr (a.totalPtr) ∧
      t.regs.get .rcx = addr (a.currPtr) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .rax = addr ((a.left.toNat+a.left.toNat)+a.left.toNat) := by
  let s15 := s
  have h15 : Ready e a s15 15 := h
  have b15 : s15.mem.read = s.mem.read := rfl
  generalize st15 : step i15 s15 = s18
  obtain ⟨pc15,l15,df15,m15,cf15,d15,r15⟩ := exec15 h15.live st15.symm
  have p15 := single ha h15 i15 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st15.symm (xs:=[]) rfl
  have h18 : Ready e a s18 18 := h15.move pc15 l15 df15 m15 .rax (by simp [sysvCalleeSaved])
    r15 (by rw [r15 _ (by decide)];exact h15.slot)
  have x15 : s18.regs.get .rax = addr ((a.left.toNat+a.left.toNat)+a.left.toNat) := by rw [d15,grax,grdx];exact plusAddr ((a.left.toNat+a.left.toNat)) (a.left.toNat) ((a.left.toNat+a.left.toNat)+a.left.toNat) (by rfl)
  have b18 : s18.mem.read = s.mem.read := by rw [m15]
  obtain ⟨s24,h24,p18,m18,r18⟩ := branch18 ha h18 (2^64 ≤ (a.left.toNat+a.left.toNat)+a.left.toNat) (by
      simp only [Cc.eval,cf15,decide_eq_true_eq];erw [grax,grdx,addrVal ok,addrVal a.left.toNat_lt])
  have b24 : s24.mem.read = s.mem.read := by rw [m18];exact b18
  exact ⟨_,
    h24,
    (p15.join p18),
    b24,
    (by rw [r18, r15 .rdi (by decide), grdi]),
    (by rw [r18, r15 .rsi (by decide), grsi]),
    (by rw [r18, r15 .rcx (by decide), grcx]),
    (by rw [r18, r15 .r8 (by decide), gr8]),
    (by rw [r18, x15])⟩

end Lantern.Proofs.X86_64.WeighJustificationAndFinalization

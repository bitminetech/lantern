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

def triplerightLog (e : Env) (_a : Args) : Log := [
    entry e 141 i141,
    entry e 144 i144]

def triplerightData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runTripleRight (ha : admitted e m a) (_he : Entry m a)
    (ok : (a.right.toNat+a.right.toNat) < 2^64)
    (h : Ready e a s 141)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr ((a.total.toNat+a.total.toNat)))
    (grdx : s.regs.get .rdx = addr (prevPick a))
    (grcx : s.regs.get .rcx = addr (a.right.toNat))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (current a))
    (gr10 : s.regs.get .r10 = addr (before a))
    (gr11 : s.regs.get .r11 = addr (header a))
    (grax : s.regs.get .rax = addr ((a.right.toNat+a.right.toNat))) :
    ∃ t, Ready e a t (if 2^64 ≤ (a.right.toNat+a.right.toNat)+a.right.toNat then 558 else 150) ∧
      Segment e s t (triplerightLog e a) (triplerightData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr ((a.total.toNat+a.total.toNat)) ∧
      t.regs.get .rdx = addr (prevPick a) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (current a) ∧
      t.regs.get .r10 = addr (before a) ∧
      t.regs.get .r11 = addr (header a) ∧
      t.regs.get .rax = addr ((a.right.toNat+a.right.toNat)+a.right.toNat) := by
  let s141 := s
  have h141 : Ready e a s141 141 := h
  have b141 : s141.mem.read = s.mem.read := rfl
  generalize st141 : step i141 s141 = s144
  obtain ⟨pc141,l141,df141,m141,cf141,d141,r141⟩ := exec141 h141.live st141.symm
  have p141 := single ha h141 i141 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st141.symm (xs:=[]) rfl
  have h144 : Ready e a s144 144 := h141.move pc141 l141 df141 m141 .rax (by simp [sysvCalleeSaved])
    r141 (by rw [r141 _ (by decide)];exact h141.slot)
  have x141 : s144.regs.get .rax = addr ((a.right.toNat+a.right.toNat)+a.right.toNat) := by rw [d141,grax,grcx];exact plusAddr ((a.right.toNat+a.right.toNat)) (a.right.toNat) ((a.right.toNat+a.right.toNat)+a.right.toNat) (by rfl)
  have b144 : s144.mem.read = s.mem.read := by rw [m141]
  obtain ⟨s150,h150,p144,m144,r144⟩ := branch144 ha h144 (2^64 ≤ (a.right.toNat+a.right.toNat)+a.right.toNat) (by
      simp only [Cc.eval,cf141,decide_eq_true_eq];erw [grax,grcx,addrVal ok,addrVal a.right.toNat_lt])
  have b150 : s150.mem.read = s.mem.read := by rw [m144];exact b144
  exact ⟨_,
    h150,
    (p141.join p144),
    b150,
    (by rw [r144, r141 .rdi (by decide), grdi]),
    (by rw [r144, r141 .rsi (by decide), grsi]),
    (by rw [r144, r141 .rdx (by decide), grdx]),
    (by rw [r144, r141 .r8 (by decide), gr8]),
    (by rw [r144, r141 .r9 (by decide), gr9]),
    (by rw [r144, r141 .r10 (by decide), gr10]),
    (by rw [r144, r141 .r11 (by decide), gr11]),
    (by rw [r144, x141])⟩

end Lantern.Proofs.X86_64.WeighJustificationAndFinalization

import LanternProofs.InactivityArithmetic
import LanternProofs.InactivityFold
import LanternProofs.X86_64.ProcessInactivityUpdates.Branches

namespace Lantern.Proofs.X86_64.ProcessInactivityUpdates

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.ProcessInactivityUpdates
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.ProcessInactivityUpdates
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
open EthLib.Consensus (hasFlag)
def clampLog (e : Env) (_a : Args) : Log := [
    entry e 225 i225,
    entry e 227 i227]

def clampData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runClamp (ha : admitted e m a) (_he : Entry m a)
    (h : Ready e a s 225)
    (grdi : s.regs.get .rdi = addr (source a idx))
    (grsi : s.regs.get .rsi = addr (biasPtr a))
    (grdx : s.regs.get .rdx = addr (recovery a))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr8 : s.regs.get .r8 = addr (current a))
    (gr9 : s.regs.get .r9 = addr (atFlag a idx))
    (gr10 : s.regs.get .r10 = addr (dest a idx))
    (gr11 : s.regs.get .r11 = addr (a.validators - idx)) :
    ∃ t, Ready e a t 232 ∧
      Segment e s t (clampLog e a) (clampData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (source a idx) ∧
      t.regs.get .rsi = addr (biasPtr a) ∧
      t.regs.get .rdx = addr (recovery a) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .r8 = addr (current a) ∧
      t.regs.get .r9 = addr (atFlag a idx) ∧
      t.regs.get .r10 = addr (dest a idx) ∧
      t.regs.get .r11 = addr (a.validators - idx) ∧
      t.regs.get .rax = addr (0) := by
  let s225 := s
  have h225 : Ready e a s225 225 := h
  have b225 : s225.mem.read = s.mem.read := rfl
  generalize st225 : step i225 s225 = s227
  obtain ⟨pc225,l225,df225,m225,d225,r225⟩ := exec225 h225.live st225.symm
  have p225 := single ha h225 i225 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st225.symm (xs:=[]) rfl
  have h227 : Ready e a s227 227 := h225.move pc225 l225 df225 m225 .rax (by simp [sysvCalleeSaved])
    r225 (by rw [r225 _ (by decide)];exact h225.slot)
  have x225 : s227.regs.get .rax = addr (0) := by exact d225
  have b227 : s227.mem.read = s.mem.read := by rw [m225]
  obtain ⟨s229,h229,p227,m227,r227⟩ := back227 ha h227
  have b229 : s229.mem.read = s.mem.read := by rw [m227];exact b227
  exact ⟨_,
    h229,
    (p225.join p227),
    b229,
    (by rw [r227, r225 .rdi (by decide), grdi]),
    (by rw [r227, r225 .rsi (by decide), grsi]),
    (by rw [r227, r225 .rdx (by decide), grdx]),
    (by rw [r227, r225 .rcx (by decide), grcx]),
    (by rw [r227, r225 .r8 (by decide), gr8]),
    (by rw [r227, r225 .r9 (by decide), gr9]),
    (by rw [r227, r225 .r10 (by decide), gr10]),
    (by rw [r227, r225 .r11 (by decide), gr11]),
    (by rw [r227, x225])⟩

end Lantern.Proofs.X86_64.ProcessInactivityUpdates

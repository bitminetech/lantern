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
def decLog (e : Env) (_a : Args) : Log := [
    entry e 176 i176,
    entry e 180 i180]

def decData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runDec (ha : admitted e m a) (_he : Entry m a)
    (nz : (a.scores idx).toNat ≠ 0)
    (h : Ready e a s 176)
    (grdi : s.regs.get .rdi = addr (source a idx))
    (grsi : s.regs.get .rsi = addr (biasPtr a))
    (grdx : s.regs.get .rdx = addr (recovery a))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr8 : s.regs.get .r8 = addr (current a))
    (gr9 : s.regs.get .r9 = addr (atFlag a idx))
    (gr10 : s.regs.get .r10 = addr (dest a idx))
    (gr11 : s.regs.get .r11 = addr (a.validators - idx))
    (grax : s.regs.get .rax = addr ((a.scores idx).toNat)) :
    ∃ t, Ready e a t 215 ∧
      Segment e s t (decLog e a) (decData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (source a idx) ∧
      t.regs.get .rsi = addr (biasPtr a) ∧
      t.regs.get .rdx = addr (recovery a) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .r8 = addr (current a) ∧
      t.regs.get .r9 = addr (atFlag a idx) ∧
      t.regs.get .r10 = addr (dest a idx) ∧
      t.regs.get .r11 = addr (a.validators - idx) ∧
      t.regs.get .rax = addr ((a.scores idx).toNat-1) := by
  let s176 := s
  have h176 : Ready e a s176 176 := h
  have b176 : s176.mem.read = s.mem.read := rfl
  generalize st176 : step i176 s176 = s180
  obtain ⟨pc176,l176,df176,m176,d176,r176⟩ := exec176 h176.live st176.symm
  have p176 := single ha h176 i176 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st176.symm (xs:=[]) rfl
  have h180 : Ready e a s180 180 := h176.move pc176 l176 df176 m176 .rax (by simp [sysvCalleeSaved])
    r176 (by rw [r176 _ (by decide)];exact h176.slot)
  have x176 : s180.regs.get .rax = addr ((a.scores idx).toNat-1) := by rw [d176,grax,subOne nz]
  have b180 : s180.mem.read = s.mem.read := by rw [m176]
  obtain ⟨s182,h182,p180,m180,r180⟩ := back180 ha h180
  have b182 : s182.mem.read = s.mem.read := by rw [m180];exact b180
  exact ⟨_,
    h182,
    (p176.join p180),
    b182,
    (by rw [r180, r176 .rdi (by decide), grdi]),
    (by rw [r180, r176 .rsi (by decide), grsi]),
    (by rw [r180, r176 .rdx (by decide), grdx]),
    (by rw [r180, r176 .rcx (by decide), grcx]),
    (by rw [r180, r176 .r8 (by decide), gr8]),
    (by rw [r180, r176 .r9 (by decide), gr9]),
    (by rw [r180, r176 .r10 (by decide), gr10]),
    (by rw [r180, r176 .r11 (by decide), gr11]),
    (by rw [r180, x176])⟩

end Lantern.Proofs.X86_64.ProcessInactivityUpdates

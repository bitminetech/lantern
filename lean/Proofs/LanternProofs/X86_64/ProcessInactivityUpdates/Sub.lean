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
def subLog (e : Env) (_a : Args) : Log := [
    entry e 229 i229]

def subData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runSub (ha : admitted e m a) (_he : Entry m a)
    (lo : recovery a ≤ n)
    (h : Ready e a s 229)
    (grdi : s.regs.get .rdi = addr (source a idx))
    (grsi : s.regs.get .rsi = addr (biasPtr a))
    (grdx : s.regs.get .rdx = addr (recovery a))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr8 : s.regs.get .r8 = addr (current a))
    (gr9 : s.regs.get .r9 = addr (atFlag a idx))
    (gr10 : s.regs.get .r10 = addr (dest a idx))
    (gr11 : s.regs.get .r11 = addr (a.validators - idx))
    (grax : s.regs.get .rax = addr (n)) :
    ∃ t, Ready e a t 232 ∧
      Segment e s t (subLog e a) (subData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (source a idx) ∧
      t.regs.get .rsi = addr (biasPtr a) ∧
      t.regs.get .rdx = addr (recovery a) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .r8 = addr (current a) ∧
      t.regs.get .r9 = addr (atFlag a idx) ∧
      t.regs.get .r10 = addr (dest a idx) ∧
      t.regs.get .r11 = addr (a.validators - idx) ∧
      t.regs.get .rax = addr (n-recovery a) := by
  let s229 := s
  have h229 : Ready e a s229 229 := h
  have b229 : s229.mem.read = s.mem.read := rfl
  generalize st229 : step i229 s229 = s232
  obtain ⟨pc229,l229,df229,m229,d229,r229⟩ := exec229 h229.live st229.symm
  have p229 := single ha h229 i229 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st229.symm (xs:=[]) rfl
  have h232 : Ready e a s232 232 := h229.move pc229 l229 df229 m229 .rax (by simp [sysvCalleeSaved])
    r229 (by rw [r229 _ (by decide)];exact h229.slot)
  have x229 : s232.regs.get .rax = addr (n-recovery a) := by rw [d229,grax,grdx,addrDiff lo]
  have b232 : s232.mem.read = s.mem.read := by rw [m229]
  exact ⟨_,
    h232,
    p229,
    b232,
    (by rw [r229 .rdi (by decide), grdi]),
    (by rw [r229 .rsi (by decide), grsi]),
    (by rw [r229 .rdx (by decide), grdx]),
    (by rw [r229 .rcx (by decide), grcx]),
    (by rw [r229 .r8 (by decide), gr8]),
    (by rw [r229 .r9 (by decide), gr9]),
    (by rw [r229 .r10 (by decide), gr10]),
    (by rw [r229 .r11 (by decide), gr11]),
    x229⟩

end Lantern.Proofs.X86_64.ProcessInactivityUpdates

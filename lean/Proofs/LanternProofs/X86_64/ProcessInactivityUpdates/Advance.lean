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
def advanceLog (e : Env) (_a : Args) : Log := [
    entry e 213 i213]

def advanceData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runAdvance (ha : admitted e m a) (_he : Entry m a)
    (h : Ready e a s 213)
    (grdi : s.regs.get .rdi = addr (source a idx))
    (grsi : s.regs.get .rsi = addr (biasPtr a))
    (grdx : s.regs.get .rdx = addr (recovery a))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr8 : s.regs.get .r8 = addr (current a))
    (gr9 : s.regs.get .r9 = addr (atFlag a idx))
    (gr10 : s.regs.get .r10 = addr (dest a idx))
    (gr11 : s.regs.get .r11 = addr (a.validators - idx))
    (grax : s.regs.get .rax = addr (n)) :
    ∃ t, Ready e a t 220 ∧
      Segment e s t (advanceLog e a) (advanceData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (source a idx) ∧
      t.regs.get .rsi = addr (biasPtr a) ∧
      t.regs.get .rdx = addr (recovery a) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .r8 = addr (current a) ∧
      t.regs.get .r9 = addr (atFlag a idx) ∧
      t.regs.get .r10 = addr (dest a idx) ∧
      t.regs.get .r11 = addr (a.validators - idx) ∧
      t.regs.get .rax = addr (n) := by
  let s213 := s
  have h213 : Ready e a s213 213 := h
  have b213 : s213.mem.read = s.mem.read := rfl
  obtain ⟨s215,h215,p213,m213,r213⟩ := back213 ha h213
  have b215 : s215.mem.read = s.mem.read := by rw [m213]
  exact ⟨_,
    h215,
    p213,
    b215,
    (by rw [r213, grdi]),
    (by rw [r213, grsi]),
    (by rw [r213, grdx]),
    (by rw [r213, grcx]),
    (by rw [r213, gr8]),
    (by rw [r213, gr9]),
    (by rw [r213, gr10]),
    (by rw [r213, gr11]),
    (by rw [r213, grax])⟩

end Lantern.Proofs.X86_64.ProcessInactivityUpdates

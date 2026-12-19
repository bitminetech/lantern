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
def testLog (e : Env) (_a : Args) : Log := [
    entry e 120 i120,
    entry e 123 i123]

def testData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runTest (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a s 120)
    (grdi : s.regs.get .rdi = addr (source a idx))
    (grsi : s.regs.get .rsi = addr (biasPtr a))
    (grdx : s.regs.get .rdx = addr (recovery a))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr8 : s.regs.get .r8 = addr (current a))
    (gr9 : s.regs.get .r9 = addr (atFlag a idx))
    (gr10 : s.regs.get .r10 = addr (dest a idx))
    (gr11 : s.regs.get .r11 = addr (a.validators - idx)) :
    ∃ t, Ready e a t (if a.validators - idx = 0 then 259 else 129) ∧
      Segment e s t (testLog e a) (testData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (source a idx) ∧
      t.regs.get .rsi = addr (biasPtr a) ∧
      t.regs.get .rdx = addr (recovery a) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .r8 = addr (current a) ∧
      t.regs.get .r9 = addr (atFlag a idx) ∧
      t.regs.get .r10 = addr (dest a idx) ∧
      t.regs.get .r11 = addr (a.validators - idx) := by
  let s120 := s
  have h120 : Ready e a s120 120 := h
  have b120 : s120.mem.read = s.mem.read := rfl
  generalize st120 : step i120 s120 = s123
  obtain ⟨pc120,l120,df120,m120,zf120,r120⟩ := exec120 h120.live st120.symm
  have p120 := single ha h120 i120 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st120.symm (xs:=[]) rfl
  have h123 : Ready e a s123 123 := h120.store pc120 l120 df120 r120 (by unfold Frame;rw [m120];exact h120.frame) rfl
  have b123 : s123.mem.read = s.mem.read := by rw [m120]
  obtain ⟨s129,h129,p123,m123,r123⟩ := branch123 ha h123 (a.validators - idx = 0) (by
      simp only [Cc.eval,zf120];rw [gr11];rw [beq_iff_eq];exact addrZero (show a.validators - idx < 2^64 by have := countLt he;omega))
  have b129 : s129.mem.read = s.mem.read := by rw [m123];exact b123
  exact ⟨_,
    h129,
    (p120.join p123),
    b129,
    (by rw [r123, r120, grdi]),
    (by rw [r123, r120, grsi]),
    (by rw [r123, r120, grdx]),
    (by rw [r123, r120, grcx]),
    (by rw [r123, r120, gr8]),
    (by rw [r123, r120, gr9]),
    (by rw [r123, r120, gr10]),
    (by rw [r123, r120, gr11])⟩

end Lantern.Proofs.X86_64.ProcessInactivityUpdates

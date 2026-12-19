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
def checkhitLog (e : Env) (_a : Args) : Log := [
    entry e 215 i215,
    entry e 218 i218]

def checkhitData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runCheckHit (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a s 215)
    (grdi : s.regs.get .rdi = addr (source a idx))
    (grsi : s.regs.get .rsi = addr (biasPtr a))
    (grdx : s.regs.get .rdx = addr (recovery a))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr8 : s.regs.get .r8 = addr (current a))
    (gr9 : s.regs.get .r9 = addr (atFlag a idx))
    (gr10 : s.regs.get .r10 = addr (dest a idx))
    (gr11 : s.regs.get .r11 = addr (a.validators - idx))
    (grax : s.regs.get .rax = addr (n)) :
    ∃ t, Ready e a t (if biasPtr a = 0 then 275 else 220) ∧
      Segment e s t (checkhitLog e a) (checkhitData e a) ∧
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
  let s215 := s
  have h215 : Ready e a s215 215 := h
  have b215 : s215.mem.read = s.mem.read := rfl
  generalize st215 : step i215 s215 = s218
  obtain ⟨pc215,l215,df215,m215,zf215,r215⟩ := exec215 h215.live st215.symm
  have p215 := single ha h215 i215 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st215.symm (xs:=[]) rfl
  have h218 : Ready e a s218 218 := h215.store pc215 l215 df215 r215 (by unfold Frame;rw [m215];exact h215.frame) rfl
  have b218 : s218.mem.read = s.mem.read := by rw [m215]
  obtain ⟨s220,h220,p218,m218,r218⟩ := branch218 ha h218 (biasPtr a = 0) (by
      simp only [Cc.eval,zf215];rw [grsi];rw [beq_iff_eq];exact addrZero (ptrLt he))
  have b220 : s220.mem.read = s.mem.read := by rw [m218];exact b218
  exact ⟨_,
    h220,
    (p215.join p218),
    b220,
    (by rw [r218, r215, grdi]),
    (by rw [r218, r215, grsi]),
    (by rw [r218, r215, grdx]),
    (by rw [r218, r215, grcx]),
    (by rw [r218, r215, gr8]),
    (by rw [r218, r215, gr9]),
    (by rw [r218, r215, gr10]),
    (by rw [r218, r215, gr11]),
    (by rw [r218, r215, grax])⟩

end Lantern.Proofs.X86_64.ProcessInactivityUpdates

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
def missLog (e : Env) (_a : Args) : Log := [
    entry e 200 i200,
    entry e 203 i203]

def missData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runMiss (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a s 200)
    (grdi : s.regs.get .rdi = addr (source a idx))
    (grsi : s.regs.get .rsi = addr (biasPtr a))
    (grdx : s.regs.get .rdx = addr (recovery a))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr8 : s.regs.get .r8 = addr (current a))
    (gr9 : s.regs.get .r9 = addr (atFlag a idx))
    (gr10 : s.regs.get .r10 = addr (dest a idx))
    (gr11 : s.regs.get .r11 = addr (a.validators - idx)) :
    ∃ t, Ready e a t (if biasPtr a = 0 then 275 else 205) ∧
      Segment e s t (missLog e a) (missData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (source a idx) ∧
      t.regs.get .rsi = addr (biasPtr a) ∧
      t.regs.get .rdx = addr (recovery a) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .r8 = addr (current a) ∧
      t.regs.get .r9 = addr (atFlag a idx) ∧
      t.regs.get .r10 = addr (dest a idx) ∧
      t.regs.get .r11 = addr (a.validators - idx) := by
  let s200 := s
  have h200 : Ready e a s200 200 := h
  have b200 : s200.mem.read = s.mem.read := rfl
  generalize st200 : step i200 s200 = s203
  obtain ⟨pc200,l200,df200,m200,zf200,r200⟩ := exec200 h200.live st200.symm
  have p200 := single ha h200 i200 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st200.symm (xs:=[]) rfl
  have h203 : Ready e a s203 203 := h200.store pc200 l200 df200 r200 (by unfold Frame;rw [m200];exact h200.frame) rfl
  have b203 : s203.mem.read = s.mem.read := by rw [m200]
  obtain ⟨s205,h205,p203,m203,r203⟩ := branch203 ha h203 (biasPtr a = 0) (by
      simp only [Cc.eval,zf200];rw [grsi];rw [beq_iff_eq];exact addrZero (ptrLt he))
  have b205 : s205.mem.read = s.mem.read := by rw [m203];exact b203
  exact ⟨_,
    h205,
    (p200.join p203),
    b205,
    (by rw [r203, r200, grdi]),
    (by rw [r203, r200, grsi]),
    (by rw [r203, r200, grdx]),
    (by rw [r203, r200, grcx]),
    (by rw [r203, r200, gr8]),
    (by rw [r203, r200, gr9]),
    (by rw [r203, r200, gr10]),
    (by rw [r203, r200, gr11])⟩

end Lantern.Proofs.X86_64.ProcessInactivityUpdates

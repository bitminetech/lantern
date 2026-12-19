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
def recoverLog (e : Env) (_a : Args) : Log := [
    entry e 220 i220,
    entry e 223 i223]

def recoverData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runRecover (ha : admitted e m a) (_he : Entry m a)
    (small : n < 2^64)
    (h : Ready e a s 220)
    (grdi : s.regs.get .rdi = addr (source a idx))
    (grsi : s.regs.get .rsi = addr (biasPtr a))
    (grdx : s.regs.get .rdx = addr (recovery a))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr8 : s.regs.get .r8 = addr (current a))
    (gr9 : s.regs.get .r9 = addr (atFlag a idx))
    (gr10 : s.regs.get .r10 = addr (dest a idx))
    (gr11 : s.regs.get .r11 = addr (a.validators - idx))
    (grax : s.regs.get .rax = addr (n)) :
    ∃ t, Ready e a t (if recovery a ≤ n then 229 else 225) ∧
      Segment e s t (recoverLog e a) (recoverData e a) ∧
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
  let s220 := s
  have h220 : Ready e a s220 220 := h
  have b220 : s220.mem.read = s.mem.read := rfl
  generalize st220 : step i220 s220 = s223
  obtain ⟨pc220,l220,df220,m220,cf220,zf220,r220⟩ := exec220 h220.live st220.symm
  have p220 := single ha h220 i220 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st220.symm (xs:=[]) rfl
  have h223 : Ready e a s223 223 := h220.store pc220 l220 df220 r220 (by unfold Frame;rw [m220];exact h220.frame) rfl
  have b223 : s223.mem.read = s.mem.read := by rw [m220]
  obtain ⟨s225,h225,p223,m223,r223⟩ := branch223 ha h223 (recovery a ≤ n) (by
      simp [Cc.eval,cf220];rw [grax,grdx,addrVal small,addrVal (recoveryLt a)])
  have b225 : s225.mem.read = s.mem.read := by rw [m223];exact b223
  exact ⟨_,
    h225,
    (p220.join p223),
    b225,
    (by rw [r223, r220, grdi]),
    (by rw [r223, r220, grsi]),
    (by rw [r223, r220, grdx]),
    (by rw [r223, r220, grcx]),
    (by rw [r223, r220, gr8]),
    (by rw [r223, r220, gr9]),
    (by rw [r223, r220, gr10]),
    (by rw [r223, r220, gr11]),
    (by rw [r223, r220, grax])⟩

end Lantern.Proofs.X86_64.ProcessInactivityUpdates

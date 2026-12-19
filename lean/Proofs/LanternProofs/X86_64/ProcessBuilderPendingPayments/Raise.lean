import LanternProofs.BuilderPaymentsArithmetic
import LanternProofs.BuilderPaymentsRotation
import LanternProofs.X86_64.ProcessBuilderPendingPayments.Branches

namespace Lantern.Proofs.X86_64.ProcessBuilderPendingPayments

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.ProcessBuilderPendingPayments
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.ProcessBuilderPendingPayments
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)

variable {acc : Nat}
def raiseLog (e : Env) (_a : Args) : Log := [
    entry e 171 i171]

def raiseData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runRaise (ha : admitted e m a) (_he : Entry m a)
    (h : Ready e a s 171)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (entryAt a a.count))
    (gr10 : s.regs.get .r10 = addr (a.count))
    (grax : s.regs.get .rax = addr (1000000000)) :
    ∃ t, Ready e a t 174 ∧
      Segment e s t (raiseLog e a) (raiseData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .r9 = addr (entryAt a a.count) ∧
      t.regs.get .r10 = addr (a.count) ∧
      t.regs.get .r11 = addr (1000000000) := by
  let s171 := s
  have h171 : Ready e a s171 171 := h
  have b171 : s171.mem.read = s.mem.read := rfl
  generalize st171 : step i171 s171 = s174
  obtain ⟨pc171,l171,df171,m171,d171,r171⟩ := exec171 h171.live st171.symm
  have p171 := single ha h171 i171 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st171.symm (xs:=[]) rfl
  have h174 : Ready e a s174 174 := h171.move pc171 l171 df171 m171 .r11 (by simp [sysvCalleeSaved])
    r171 (by rw [r171 _ (by decide)];exact h171.slot)
  have x171 : s174.regs.get .r11 = addr (1000000000) := by rw [d171,grax]
  have b174 : s174.mem.read = s.mem.read := by rw [m171]
  exact ⟨_,
    h174,
    p171,
    b174,
    (by rw [r171 .rdi (by decide), grdi]),
    (by rw [r171 .rcx (by decide), grcx]),
    (by rw [r171 .r9 (by decide), gr9]),
    (by rw [r171 .r10 (by decide), gr10]),
    x171⟩

end Lantern.Proofs.X86_64.ProcessBuilderPendingPayments

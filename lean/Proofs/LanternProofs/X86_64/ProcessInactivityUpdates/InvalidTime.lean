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
def invalidtimeLog (e : Env) (_a : Args) : Log := [
    entry e 66 i66,
    entry e 68 i68]

def invalidtimeData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runInvalidTime (ha : admitted e m a) (_he : Entry m a)
    (h : Ready e a s 66)
    (grdi : s.regs.get .rdi = addr (a.state))
    (_grsi : s.regs.get .rsi = addr (a.config))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr11 : s.regs.get .r11 = addr (a.validators))
    (gr8 : s.regs.get .r8 = addr (current a))
    (grdx : s.regs.get .rdx = addr (0)) :
    ∃ t, Ready e a t 90 ∧
      Segment e s t (invalidtimeLog e a) (invalidtimeData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr (0) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .r11 = addr (a.validators) ∧
      t.regs.get .r8 = addr (current a) ∧
      t.regs.get .rdx = addr (0) := by
  let s66 := s
  have h66 : Ready e a s66 66 := h
  have b66 : s66.mem.read = s.mem.read := rfl
  generalize st66 : step i66 s66 = s68
  obtain ⟨pc66,l66,df66,m66,d66,r66⟩ := exec66 h66.live st66.symm
  have p66 := single ha h66 i66 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st66.symm (xs:=[]) rfl
  have h68 : Ready e a s68 68 := h66.move pc66 l66 df66 m66 .rsi (by simp [sysvCalleeSaved])
    r66 (by rw [r66 _ (by decide)];exact h66.slot)
  have x66 : s68.regs.get .rsi = addr (0) := by exact d66
  have b68 : s68.mem.read = s.mem.read := by rw [m66]
  obtain ⟨s70,h70,p68,m68,r68⟩ := back68 ha h68
  have b70 : s70.mem.read = s.mem.read := by rw [m68];exact b68
  exact ⟨_,
    h70,
    (p66.join p68),
    b70,
    (by rw [r68, r66 .rdi (by decide), grdi]),
    (by rw [r68, x66]),
    (by rw [r68, r66 .rcx (by decide), grcx]),
    (by rw [r68, r66 .r11 (by decide), gr11]),
    (by rw [r68, r66 .r8 (by decide), gr8]),
    (by rw [r68, r66 .rdx (by decide), grdx])⟩

end Lantern.Proofs.X86_64.ProcessInactivityUpdates

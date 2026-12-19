import LanternProofs.ConsolidationsArithmetic
import LanternProofs.ConsolidationsFold
import LanternProofs.X86_64.ProcessPendingConsolidations.Branches

namespace Lantern.Proofs.X86_64.ProcessPendingConsolidations

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.ProcessPendingConsolidations
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.ProcessPendingConsolidations
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)

variable {xs : Array UInt64}
variable {j : Nat}
def lowerLog (e : Env) (_a : Args) : Log := [
    entry e 121 i121]

def lowerData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runLower (ha : admitted e m a) (_he : Entry m a)
    (h : Ready e a s 121)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (ticket a idx))
    (grdx : s.regs.get .rdx = addr (a.count - idx))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr8 : s.regs.get .r8 = addr (following a))
    (gr11 : s.regs.get .r11 = addr (cell a (src a idx)))
    (gr9 : s.regs.get .r9 = addr (cell a (dst a idx)))
    (gr10 : s.regs.get .r10 = addr (bal xs (src a idx)))
    (_grax : s.regs.get .rax = addr (effective a idx)) :
    ∃ t, Ready e a t 124 ∧
      Segment e s t (lowerLog e a) (lowerData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr (ticket a idx) ∧
      t.regs.get .rdx = addr (a.count - idx) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .r8 = addr (following a) ∧
      t.regs.get .r11 = addr (cell a (src a idx)) ∧
      t.regs.get .r9 = addr (cell a (dst a idx)) ∧
      t.regs.get .r10 = addr (bal xs (src a idx)) ∧
      t.regs.get .rax = addr (bal xs (src a idx)) := by
  let s121 := s
  have h121 : Ready e a s121 121 := h
  have b121 : s121.mem.read = s.mem.read := rfl
  generalize st121 : step i121 s121 = s124
  obtain ⟨pc121,l121,df121,m121,d121,r121⟩ := exec121 h121.live st121.symm
  have p121 := single ha h121 i121 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st121.symm (xs:=[]) rfl
  have h124 : Ready e a s124 124 := h121.move pc121 l121 df121 m121 .rax (by simp [sysvCalleeSaved])
    r121 (by rw [r121 _ (by decide)];exact h121.slot)
  have x121 : s124.regs.get .rax = addr (bal xs (src a idx)) := by rw [d121,gr10]
  have b124 : s124.mem.read = s.mem.read := by rw [m121]
  exact ⟨_,
    h124,
    p121,
    b124,
    (by rw [r121 .rdi (by decide), grdi]),
    (by rw [r121 .rsi (by decide), grsi]),
    (by rw [r121 .rdx (by decide), grdx]),
    (by rw [r121 .rcx (by decide), grcx]),
    (by rw [r121 .r8 (by decide), gr8]),
    (by rw [r121 .r11 (by decide), gr11]),
    (by rw [r121 .r9 (by decide), gr9]),
    (by rw [r121 .r10 (by decide), gr10]),
    x121⟩

end Lantern.Proofs.X86_64.ProcessPendingConsolidations

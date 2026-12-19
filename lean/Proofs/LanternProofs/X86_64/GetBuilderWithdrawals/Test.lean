import LanternProofs.GetBuilderWithdrawals
import LanternProofs.X86_64.GetBuilderWithdrawals.Branches

namespace Lantern.Proofs.X86_64.GetBuilderWithdrawals

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetBuilderWithdrawals
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.GetBuilderWithdrawals
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}

def testLog (e : Env) (_a : Args) : Log := [
    entry e 113 i113,
    entry e 116 i116]

def testData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runTest (ha : admitted e m a)
    (hn : n < 2^64)
    (h : Ready e a s 113) (orig : Bank m a (5 + idx*6) s.mem.read)
    (grdi : s.regs.get .rdi = addr (source a idx))
    (grsi : s.regs.get .rsi = addr (a.first + idx))
    (grdx : s.regs.get .rdx = addr (n))
    (grcx : s.regs.get .rcx = addr (dest a idx))
    (gr9 : s.regs.get .r9 = addr (2^40)) :
    ∃ t, Ready e a t (if n = 0 then 182 else 118) ∧
      Segment e s t (testLog e a) (testData e a) ∧
      Bank m a (5 + idx*6) t.mem.read ∧
      t.regs.get .rdi = addr (source a idx) ∧
      t.regs.get .rsi = addr (a.first + idx) ∧
      t.regs.get .rdx = addr (n) ∧
      t.regs.get .rcx = addr (dest a idx) ∧
      t.regs.get .r9 = addr (2^40) := by
  let s113 := s
  have h113 : Ready e a s113 113 := h
  have b113 : Bank m a (5 + idx*6) s113.mem.read := orig
  generalize st113 : step i113 s113 = s116
  obtain ⟨pc113,l113,df113,m113,zf113,r113⟩ := exec113 h113.live st113.symm
  have p113 := single ha h113 i113 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st113.symm (xs:=[]) rfl
  have h116 : Ready e a s116 116 := h113.store pc113 l113 df113 r113 (by unfold Frame;rw [m113];exact h113.frame) rfl
  have b116 : Bank m a (5 + idx*6) s116.mem.read := by rw [m113];exact b113
  obtain ⟨s118,h118,p116,m116,r116⟩ := branch116 ha h116 (n = 0) (by
      simp only [Cc.eval,zf113,beq_iff_eq];rw [grdx];exact AddBuilderToRegistry.addrZero hn)
  have b118 : Bank m a (5 + idx*6) s118.mem.read := by rw [m116];exact b116
  exact ⟨_,
    h118,
    (p113.join p116),
    b118,
    (by rw [r116, r113, grdi]),
    (by rw [r116, r113, grsi]),
    (by rw [r116, r113, grdx]),
    (by rw [r116, r113, grcx]),
    (by rw [r116, r113, gr9])⟩

end Lantern.Proofs.X86_64.GetBuilderWithdrawals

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

def trimLog (e : Env) (_a : Args) : Log := [
    entry e 35 i35]

def trimData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runTrim (ha : admitted e m a)
    (h : Ready e a s 35) (orig : s.mem.read = m)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (a.number))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr8 : s.regs.get .r8 = addr (a.queued)) :
    ∃ t, Ready e a t 38 ∧
      Segment e s t (trimLog e a) (trimData e a) ∧
      t.mem.read = m ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr (a.number) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .rdx = addr (a.queued) := by
  let s35 := s
  have h35 : Ready e a s35 35 := h
  have b35 : s35.mem.read = m := orig
  generalize st35 : step i35 s35 = s38
  obtain ⟨pc35,l35,df35,m35,d35,r35⟩ := exec35 h35.live st35.symm
  have p35 := single ha h35 i35 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st35.symm (xs:=[]) rfl
  have h38 : Ready e a s38 38 := h35.move pc35 l35 df35 m35 .rdx (by simp [sysvCalleeSaved])
    r35 (by rw [r35 _ (by decide)];exact h35.slot)
  have x35 : s38.regs.get .rdx = addr (a.queued) := by exact d35.trans gr8
  have b38 : s38.mem.read = m := by rw [m35];exact b35
  exact ⟨_,
    h38,
    p35,
    b38,
    (by rw [r35 .rdi (by decide), grdi]),
    (by rw [r35 .rsi (by decide), grsi]),
    (by rw [r35 .rcx (by decide), grcx]),
    x35⟩

end Lantern.Proofs.X86_64.GetBuilderWithdrawals

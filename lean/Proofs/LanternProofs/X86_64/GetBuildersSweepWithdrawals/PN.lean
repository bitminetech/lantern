import LanternProofs.BuilderSweepArithmetic
import LanternProofs.GetBuildersSweepWithdrawals
import LanternProofs.X86_64.GetBuildersSweepWithdrawals.Flags

namespace Lantern.Proofs.X86_64.GetBuildersSweepWithdrawals

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetBuildersSweepWithdrawals
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.GetBuildersSweepWithdrawals
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Reference.GetBuilderWithdrawals (listBytes maxCount)
open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero)
open Lantern.Reference.GetIndexForNewBuilder (buildersOffset u64At_lt)
open EthLib.Consensus (Withdrawal)
variable {ws : Array Withdrawal} {next : UInt64} {sum : UInt64} {j : Nat}

def pnLog (e : Env) (_a : Args) : Log := [
    entry e 185 i185,
    entry e 189 i189,
    entry e 193 i193]

def pnData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runPN (ha : admitted e m a) (_he : Entry m a)
    (pub : Published m a s.mem.read ws next k) (small : ws.size ≤ limit a)
    (h : Ready e a s 185)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (a.prior))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (idx))
    (gr11 : s.regs.get .r11 = addr ((named idx).toNat))
    (grsi : s.regs.get .rsi = addr (sum.toNat))
    (grcx : s.regs.get .rcx = addr (cursor a j))
    (gr10 : s.regs.get .r10 = addr (n+1)) :
    ∃ t, Ready e a t 158 ∧
      Segment e s t (pnLog e a) (pnData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rdx = addr (a.prior) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (idx) ∧
      t.regs.get .r11 = addr ((named idx).toNat) ∧
      t.regs.get .rsi = addr (sum.toNat) ∧
      t.regs.get .rcx = addr (cursor a (j+1)) ∧
      t.regs.get .r10 = addr (n) := by
  let s185 := s
  have h185 : Ready e a s185 185 := h
  have b185 : s185.mem.read = s.mem.read := rfl
  have hk := pub.done.1
  have read := frame pub small
  generalize st185 : step i185 s185 = s189
  obtain ⟨pc185,l185,df185,m185,d185,r185⟩ := exec185 h185.live st185.symm
  have p185 := single ha h185 i185 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st185.symm (xs:=[]) rfl
  have h189 : Ready e a s189 189 := h185.move pc185 l185 df185 m185 .rcx (by simp [sysvCalleeSaved])
    r185 (by rw [r185 _ (by decide)];exact h185.slot)
  have x185 : s189.regs.get .rcx = addr (cursor a (j+1)) := by rw [d185,grcx];exact newCursor a.prior j
  have b189 : s189.mem.read = s.mem.read := by rw [m185]
  generalize st189 : step i189 s189 = s193
  obtain ⟨pc189,l189,df189,m189,d189,r189⟩ := exec189 h189.live st189.symm
  have p189 := single ha h189 i189 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st189.symm (xs:=[]) rfl
  have h193 : Ready e a s193 193 := h189.move pc189 l189 df189 m189 .r10 (by simp [sysvCalleeSaved])
    r189 (by rw [r189 _ (by decide)];exact h189.slot)
  have x189 : s193.regs.get .r10 = addr (n) := by rw [d189,r185 .r10 (by decide),gr10,AddBuilderToRegistry.decOne]
  have b193 : s193.mem.read = s.mem.read := by rw [m189];exact b189
  obtain ⟨s195,h195,p193,m193,r193⟩ := back193 ha h193
  have b195 : s195.mem.read = s.mem.read := by rw [m193];exact b193
  exact ⟨_,
    h195,
    ((p185.join p189).join p193),
    b195,
    (by rw [r193, r189 .rdi (by decide), r185 .rdi (by decide), grdi]),
    (by rw [r193, r189 .rdx (by decide), r185 .rdx (by decide), grdx]),
    (by rw [r193, r189 .r8 (by decide), r185 .r8 (by decide), gr8]),
    (by rw [r193, r189 .r9 (by decide), r185 .r9 (by decide), gr9]),
    (by rw [r193, r189 .r11 (by decide), r185 .r11 (by decide), gr11]),
    (by rw [r193, r189 .rsi (by decide), r185 .rsi (by decide), grsi]),
    (by rw [r193, r189 .rcx (by decide), x185]),
    (by rw [r193, x189])⟩

end Lantern.Proofs.X86_64.GetBuildersSweepWithdrawals

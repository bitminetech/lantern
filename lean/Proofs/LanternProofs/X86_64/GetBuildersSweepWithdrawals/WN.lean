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

def wnLog (e : Env) (_a : Args) : Log := [
    entry e 229 i229,
    entry e 233 i233,
    entry e 237 i237]

def wnData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runWN (ha : admitted e m a) (_he : Entry m a)
    (pub : Published m a s.mem.read ws next k) (small : ws.size ≤ limit a)
    (h : Ready e a s 229)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (a.prior))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (idx))
    (gr11 : s.regs.get .r11 = addr ((named idx).toNat))
    (grsi : s.regs.get .rsi = addr (sum.toNat))
    (grcx : s.regs.get .rcx = addr (dest a j))
    (gr10 : s.regs.get .r10 = addr (n+1)) :
    ∃ t, Ready e a t 202 ∧
      Segment e s t (wnLog e a) (wnData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rdx = addr (a.prior) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (idx) ∧
      t.regs.get .r11 = addr ((named idx).toNat) ∧
      t.regs.get .rsi = addr (sum.toNat) ∧
      t.regs.get .rcx = addr (dest a (j+1)) ∧
      t.regs.get .r10 = addr (n) := by
  let s229 := s
  have h229 : Ready e a s229 229 := h
  have b229 : s229.mem.read = s.mem.read := rfl
  have hk := pub.done.1
  have read := frame pub small
  generalize st229 : step i229 s229 = s233
  obtain ⟨pc229,l229,df229,m229,d229,r229⟩ := exec229 h229.live st229.symm
  have p229 := single ha h229 i229 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st229.symm (xs:=[]) rfl
  have h233 : Ready e a s233 233 := h229.move pc229 l229 df229 m229 .rcx (by simp [sysvCalleeSaved])
    r229 (by rw [r229 _ (by decide)];exact h229.slot)
  have x229 : s233.regs.get .rcx = addr (dest a (j+1)) := by rw [d229,grcx];exact newCursor a.out j
  have b233 : s233.mem.read = s.mem.read := by rw [m229]
  generalize st233 : step i233 s233 = s237
  obtain ⟨pc233,l233,df233,m233,d233,r233⟩ := exec233 h233.live st233.symm
  have p233 := single ha h233 i233 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st233.symm (xs:=[]) rfl
  have h237 : Ready e a s237 237 := h233.move pc233 l233 df233 m233 .r10 (by simp [sysvCalleeSaved])
    r233 (by rw [r233 _ (by decide)];exact h233.slot)
  have x233 : s237.regs.get .r10 = addr (n) := by rw [d233,r229 .r10 (by decide),gr10,AddBuilderToRegistry.decOne]
  have b237 : s237.mem.read = s.mem.read := by rw [m233];exact b233
  obtain ⟨s239,h239,p237,m237,r237⟩ := back237 ha h237
  have b239 : s239.mem.read = s.mem.read := by rw [m237];exact b237
  exact ⟨_,
    h239,
    ((p229.join p233).join p237),
    b239,
    (by rw [r237, r233 .rdi (by decide), r229 .rdi (by decide), grdi]),
    (by rw [r237, r233 .rdx (by decide), r229 .rdx (by decide), grdx]),
    (by rw [r237, r233 .r8 (by decide), r229 .r8 (by decide), gr8]),
    (by rw [r237, r233 .r9 (by decide), r229 .r9 (by decide), gr9]),
    (by rw [r237, r233 .r11 (by decide), r229 .r11 (by decide), gr11]),
    (by rw [r237, r233 .rsi (by decide), r229 .rsi (by decide), grsi]),
    (by rw [r237, r233 .rcx (by decide), x229]),
    (by rw [r237, x233])⟩

end Lantern.Proofs.X86_64.GetBuildersSweepWithdrawals

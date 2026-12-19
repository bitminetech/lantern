import LanternProofs.ValidatorSweepMatching
import LanternProofs.GetValidatorsSweepWithdrawals
import LanternProofs.X86_64.GetValidatorsSweepWithdrawals.Flags

namespace Lantern.Proofs.X86_64.GetValidatorsSweepWithdrawals

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetValidatorsSweepWithdrawals
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.GetValidatorsSweepWithdrawals
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Reference.GetBuilderWithdrawals (listBytes maxCount)
open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero)
open Lantern.Reference.GetIndexForNewBuilder (u64At_lt)
open EthLib.Consensus (Withdrawal)
variable {ws : Array Withdrawal} {next : UInt64} {sum : UInt64} {j : Nat}

def wnLog (e : Env) (_a : Args) : Log := [
    entry e 219 i219,
    entry e 223 i223,
    entry e 227 i227]

def wnData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runWN (ha : admitted e m a) (_he : Entry m a)
    (pub : Published m a s.mem.read ws next k) (small : ws.size ≤ limit a)
    (h : Ready e a s 219)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (a.prior))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (idx))
    (gr11 : s.regs.get .r11 = addr ((named idx).toNat))
    (grsi : s.regs.get .rsi = addr (sum.toNat))
    (grcx : s.regs.get .rcx = addr (dest a j))
    (gr10 : s.regs.get .r10 = addr (n+1)) :
    ∃ t, Ready e a t 192 ∧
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
  let s219 := s
  have h219 : Ready e a s219 219 := h
  have b219 : s219.mem.read = s.mem.read := rfl
  have hk := pub.done.1
  have read := frame pub small
  generalize st219 : step i219 s219 = s223
  obtain ⟨pc219,l219,df219,m219,d219,r219⟩ := exec219 h219.live st219.symm
  have p219 := single ha h219 i219 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st219.symm (xs:=[]) rfl
  have h223 : Ready e a s223 223 := h219.move pc219 l219 df219 m219 .rcx (by simp [sysvCalleeSaved])
    r219 (by rw [r219 _ (by decide)];exact h219.slot)
  have x219 : s223.regs.get .rcx = addr (dest a (j+1)) := by rw [d219,grcx];exact newCursor a.out j
  have b223 : s223.mem.read = s.mem.read := by rw [m219]
  generalize st223 : step i223 s223 = s227
  obtain ⟨pc223,l223,df223,m223,d223,r223⟩ := exec223 h223.live st223.symm
  have p223 := single ha h223 i223 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st223.symm (xs:=[]) rfl
  have h227 : Ready e a s227 227 := h223.move pc223 l223 df223 m223 .r10 (by simp [sysvCalleeSaved])
    r223 (by rw [r223 _ (by decide)];exact h223.slot)
  have x223 : s227.regs.get .r10 = addr (n) := by rw [d223,r219 .r10 (by decide),gr10,AddBuilderToRegistry.decOne]
  have b227 : s227.mem.read = s.mem.read := by rw [m223];exact b223
  obtain ⟨s229,h229,p227,m227,r227⟩ := back227 ha h227
  have b229 : s229.mem.read = s.mem.read := by rw [m227];exact b227
  exact ⟨_,
    h229,
    ((p219.join p223).join p227),
    b229,
    (by rw [r227, r223 .rdi (by decide), r219 .rdi (by decide), grdi]),
    (by rw [r227, r223 .rdx (by decide), r219 .rdx (by decide), grdx]),
    (by rw [r227, r223 .r8 (by decide), r219 .r8 (by decide), gr8]),
    (by rw [r227, r223 .r9 (by decide), r219 .r9 (by decide), gr9]),
    (by rw [r227, r223 .r11 (by decide), r219 .r11 (by decide), gr11]),
    (by rw [r227, r223 .rsi (by decide), r219 .rsi (by decide), grsi]),
    (by rw [r227, r223 .rcx (by decide), x219]),
    (by rw [r227, x223])⟩

end Lantern.Proofs.X86_64.GetValidatorsSweepWithdrawals

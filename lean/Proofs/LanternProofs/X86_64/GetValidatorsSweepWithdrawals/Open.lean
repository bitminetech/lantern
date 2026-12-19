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

def openLog (e : Env) (_a : Args) : Log := [
    entry e 140 i140,
    entry e 143 i143,
    entry e 145 i145]

def openData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runOpen (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem.read ws next k) (small : ws.size ≤ limit a)
    (hi : idx < a.validators)
    (h : Ready e a s 140)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (a.prior))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (idx))
    (gr10 : s.regs.get .r10 = addr (a.used)) :
    ∃ t, Ready e a t 148 ∧
      Segment e s t (openLog e a) (openData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rdx = addr (a.prior) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (idx) ∧
      t.regs.get .r11 = addr ((named idx).toNat) ∧
      t.regs.get .rsi = addr (0) ∧
      t.regs.get .rcx = addr (a.prior) ∧
      t.regs.get .r10 = addr (a.used) := by
  let s140 := s
  have h140 : Ready e a s140 140 := h
  have b140 : s140.mem.read = s.mem.read := rfl
  have hk := pub.done.1
  have read := frame pub small
  generalize st140 : step i140 s140 = s143
  obtain ⟨pc140,l140,df140,m140,d140,r140⟩ := exec140 h140.live st140.symm
  have p140 := single ha h140 i140 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st140.symm (xs:=[]) rfl
  have h143 : Ready e a s143 143 := h140.move pc140 l140 df140 m140 .r11 (by simp [sysvCalleeSaved])
    r140 (by rw [r140 _ (by decide)];exact h140.slot)
  have x140 : s143.regs.get .r11 = addr ((named idx).toNat) := by rw [d140,gr9,← idEq idx (Nat.lt_trans hi he.validatorsLt)]
  have b143 : s143.mem.read = s.mem.read := by rw [m140]
  generalize st143 : step i143 s143 = s145
  obtain ⟨pc143,l143,df143,m143,d143,r143⟩ := exec143 h143.live st143.symm
  have p143 := single ha h143 i143 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st143.symm (xs:=[]) rfl
  have h145 : Ready e a s145 145 := h143.move pc143 l143 df143 m143 .rsi (by simp [sysvCalleeSaved])
    r143 (by rw [r143 _ (by decide)];exact h143.slot)
  have x143 : s145.regs.get .rsi = addr (0) := by exact d143
  have b145 : s145.mem.read = s.mem.read := by rw [m143];exact b143
  generalize st145 : step i145 s145 = s148
  obtain ⟨pc145,l145,df145,m145,d145,r145⟩ := exec145 h145.live st145.symm
  have p145 := single ha h145 i145 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st145.symm (xs:=[]) rfl
  have h148 : Ready e a s148 148 := h145.move pc145 l145 df145 m145 .rcx (by simp [sysvCalleeSaved])
    r145 (by rw [r145 _ (by decide)];exact h145.slot)
  have x145 : s148.regs.get .rcx = addr (a.prior) := by rw [d145,r143 .rdx (by decide),r140 .rdx (by decide),grdx]
  have b148 : s148.mem.read = s.mem.read := by rw [m145];exact b145
  exact ⟨_,
    h148,
    ((p140.join p143).join p145),
    b148,
    (by rw [r145 .rdi (by decide), r143 .rdi (by decide), r140 .rdi (by decide), grdi]),
    (by rw [r145 .rdx (by decide), r143 .rdx (by decide), r140 .rdx (by decide), grdx]),
    (by rw [r145 .r8 (by decide), r143 .r8 (by decide), r140 .r8 (by decide), gr8]),
    (by rw [r145 .r9 (by decide), r143 .r9 (by decide), r140 .r9 (by decide), gr9]),
    (by rw [r145 .r11 (by decide), r143 .r11 (by decide), x140]),
    (by rw [r145 .rsi (by decide), x143]),
    x145,
    (by rw [r145 .r10 (by decide), r143 .r10 (by decide), r140 .r10 (by decide), gr10])⟩

end Lantern.Proofs.X86_64.GetValidatorsSweepWithdrawals

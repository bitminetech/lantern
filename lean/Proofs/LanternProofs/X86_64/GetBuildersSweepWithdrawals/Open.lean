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

def openLog (e : Env) (_a : Args) : Log := [
    entry e 140 i140,
    entry e 150 i150,
    entry e 153 i153,
    entry e 155 i155]

def openData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runOpen (ha : admitted e m a) (_he : Entry m a)
    (pub : Published m a s.mem.read ws next k) (small : ws.size ≤ limit a)
    (h : Ready e a s 140)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (a.prior))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (idx))
    (gr10 : s.regs.get .r10 = addr (a.used)) :
    ∃ t, Ready e a t 158 ∧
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
  generalize st140 : step i140 s140 = s150
  obtain ⟨pc140,l140,df140,m140,d140,r140⟩ := exec140 h140.live st140.symm
  have p140 := single ha h140 i140 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st140.symm (xs:=[]) rfl
  have h150 : Ready e a s150 150 := h140.move pc140 l140 df140 m140 .r11 (by simp [sysvCalleeSaved])
    r140 (by rw [r140 _ (by decide)];exact h140.slot)
  have x140 : s150.regs.get .r11 = addr (2^40) := by exact d140
  have b150 : s150.mem.read = s.mem.read := by rw [m140]
  generalize st150 : step i150 s150 = s153
  obtain ⟨pc150,l150,df150,m150,d150,r150⟩ := exec150 h150.live st150.symm
  have p150 := single ha h150 i150 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st150.symm (xs:=[]) rfl
  have h153 : Ready e a s153 153 := h150.move pc150 l150 df150 m150 .r11 (by simp [sysvCalleeSaved])
    r150 (by rw [r150 _ (by decide)];exact h150.slot)
  have x150 : s153.regs.get .r11 = addr ((named idx).toNat) := by rw [d150,x140,r140 .r9 (by decide),gr9,BitVec.or_comm,flagEq]
  have b153 : s153.mem.read = s.mem.read := by rw [m150];exact b150
  generalize st153 : step i153 s153 = s155
  obtain ⟨pc153,l153,df153,m153,d153,r153⟩ := exec153 h153.live st153.symm
  have p153 := single ha h153 i153 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st153.symm (xs:=[]) rfl
  have h155 : Ready e a s155 155 := h153.move pc153 l153 df153 m153 .rsi (by simp [sysvCalleeSaved])
    r153 (by rw [r153 _ (by decide)];exact h153.slot)
  have x153 : s155.regs.get .rsi = addr (0) := by exact d153
  have b155 : s155.mem.read = s.mem.read := by rw [m153];exact b153
  generalize st155 : step i155 s155 = s158
  obtain ⟨pc155,l155,df155,m155,d155,r155⟩ := exec155 h155.live st155.symm
  have p155 := single ha h155 i155 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st155.symm (xs:=[]) rfl
  have h158 : Ready e a s158 158 := h155.move pc155 l155 df155 m155 .rcx (by simp [sysvCalleeSaved])
    r155 (by rw [r155 _ (by decide)];exact h155.slot)
  have x155 : s158.regs.get .rcx = addr (a.prior) := by rw [d155,r153 .rdx (by decide),r150 .rdx (by decide),r140 .rdx (by decide),grdx]
  have b158 : s158.mem.read = s.mem.read := by rw [m155];exact b155
  exact ⟨_,
    h158,
    (((p140.join p150).join p153).join p155),
    b158,
    (by rw [r155 .rdi (by decide), r153 .rdi (by decide), r150 .rdi (by decide), r140 .rdi (by decide), grdi]),
    (by rw [r155 .rdx (by decide), r153 .rdx (by decide), r150 .rdx (by decide), r140 .rdx (by decide), grdx]),
    (by rw [r155 .r8 (by decide), r153 .r8 (by decide), r150 .r8 (by decide), r140 .r8 (by decide), gr8]),
    (by rw [r155 .r9 (by decide), r153 .r9 (by decide), r150 .r9 (by decide), r140 .r9 (by decide), gr9]),
    (by rw [r155 .r11 (by decide), r153 .r11 (by decide), x150]),
    (by rw [r155 .rsi (by decide), x153]),
    x155,
    (by rw [r155 .r10 (by decide), r153 .r10 (by decide), r150 .r10 (by decide), r140 .r10 (by decide), gr10])⟩

end Lantern.Proofs.X86_64.GetBuildersSweepWithdrawals

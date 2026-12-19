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

def pnLog (e : Env) (_a : Args) : Log := [
    entry e 175 i175,
    entry e 179 i179,
    entry e 183 i183]

def pnData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runPN (ha : admitted e m a) (_he : Entry m a)
    (pub : Published m a s.mem.read ws next k) (small : ws.size ≤ limit a)
    (h : Ready e a s 175)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (a.prior))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (idx))
    (gr11 : s.regs.get .r11 = addr ((named idx).toNat))
    (grsi : s.regs.get .rsi = addr (sum.toNat))
    (grcx : s.regs.get .rcx = addr (cursor a j))
    (gr10 : s.regs.get .r10 = addr (n+1)) :
    ∃ t, Ready e a t 148 ∧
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
  let s175 := s
  have h175 : Ready e a s175 175 := h
  have b175 : s175.mem.read = s.mem.read := rfl
  have hk := pub.done.1
  have read := frame pub small
  generalize st175 : step i175 s175 = s179
  obtain ⟨pc175,l175,df175,m175,d175,r175⟩ := exec175 h175.live st175.symm
  have p175 := single ha h175 i175 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st175.symm (xs:=[]) rfl
  have h179 : Ready e a s179 179 := h175.move pc175 l175 df175 m175 .rcx (by simp [sysvCalleeSaved])
    r175 (by rw [r175 _ (by decide)];exact h175.slot)
  have x175 : s179.regs.get .rcx = addr (cursor a (j+1)) := by rw [d175,grcx];exact newCursor a.prior j
  have b179 : s179.mem.read = s.mem.read := by rw [m175]
  generalize st179 : step i179 s179 = s183
  obtain ⟨pc179,l179,df179,m179,d179,r179⟩ := exec179 h179.live st179.symm
  have p179 := single ha h179 i179 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st179.symm (xs:=[]) rfl
  have h183 : Ready e a s183 183 := h179.move pc179 l179 df179 m179 .r10 (by simp [sysvCalleeSaved])
    r179 (by rw [r179 _ (by decide)];exact h179.slot)
  have x179 : s183.regs.get .r10 = addr (n) := by rw [d179,r175 .r10 (by decide),gr10,AddBuilderToRegistry.decOne]
  have b183 : s183.mem.read = s.mem.read := by rw [m179];exact b179
  obtain ⟨s185,h185,p183,m183,r183⟩ := back183 ha h183
  have b185 : s185.mem.read = s.mem.read := by rw [m183];exact b183
  exact ⟨_,
    h185,
    ((p175.join p179).join p183),
    b185,
    (by rw [r183, r179 .rdi (by decide), r175 .rdi (by decide), grdi]),
    (by rw [r183, r179 .rdx (by decide), r175 .rdx (by decide), grdx]),
    (by rw [r183, r179 .r8 (by decide), r175 .r8 (by decide), gr8]),
    (by rw [r183, r179 .r9 (by decide), r175 .r9 (by decide), gr9]),
    (by rw [r183, r179 .r11 (by decide), r175 .r11 (by decide), gr11]),
    (by rw [r183, r179 .rsi (by decide), r175 .rsi (by decide), grsi]),
    (by rw [r183, r179 .rcx (by decide), x175]),
    (by rw [r183, x179])⟩

end Lantern.Proofs.X86_64.GetValidatorsSweepWithdrawals

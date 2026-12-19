import LanternProofs.PartialSweepAmounts
import LanternProofs.GetPendingPartialWithdrawals
import LanternProofs.X86_64.GetPendingPartialWithdrawals.Flags

namespace Lantern.Proofs.X86_64.GetPendingPartialWithdrawals

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetPendingPartialWithdrawals
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.GetPendingPartialWithdrawals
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
    entry e 159 i159,
    entry e 161 i161]

def openData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runOpen (ha : admitted e m a) (_he : Entry m a)
    (pub : Published m a s.mem.read ws next k) (small : ws.size ≤ limit a)
    (h : Ready e a s 159)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (a.prior))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (pending a k))
    (gr10 : s.regs.get .r10 = addr (a.used))
    (gr11 : s.regs.get .r11 = addr (idx)) :
    ∃ t, Ready e a t 164 ∧
      Segment e s t (openLog e a) (openData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rdx = addr (a.prior) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (pending a k) ∧
      t.regs.get .r11 = addr (idx) ∧
      t.regs.get .rsi = addr (0) ∧
      t.regs.get .rcx = addr (a.prior) ∧
      t.regs.get .r10 = addr (a.used) := by
  let s159 := s
  have h159 : Ready e a s159 159 := h
  have b159 : s159.mem.read = s.mem.read := rfl
  have hk := pub.done.1
  have read := frame pub small
  generalize st159 : step i159 s159 = s161
  obtain ⟨pc159,l159,df159,m159,d159,r159⟩ := exec159 h159.live st159.symm
  have p159 := single ha h159 i159 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st159.symm (xs:=[]) rfl
  have h161 : Ready e a s161 161 := h159.move pc159 l159 df159 m159 .rsi (by simp [sysvCalleeSaved])
    r159 (by rw [r159 _ (by decide)];exact h159.slot)
  have x159 : s161.regs.get .rsi = addr (0) := by exact d159
  have b161 : s161.mem.read = s.mem.read := by rw [m159]
  generalize st161 : step i161 s161 = s164
  obtain ⟨pc161,l161,df161,m161,d161,r161⟩ := exec161 h161.live st161.symm
  have p161 := single ha h161 i161 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st161.symm (xs:=[]) rfl
  have h164 : Ready e a s164 164 := h161.move pc161 l161 df161 m161 .rcx (by simp [sysvCalleeSaved])
    r161 (by rw [r161 _ (by decide)];exact h161.slot)
  have x161 : s164.regs.get .rcx = addr (a.prior) := by rw [d161,r159 .rdx (by decide),grdx]
  have b164 : s164.mem.read = s.mem.read := by rw [m161];exact b161
  exact ⟨_,
    h164,
    (p159.join p161),
    b164,
    (by rw [r161 .rdi (by decide), r159 .rdi (by decide), grdi]),
    (by rw [r161 .rdx (by decide), r159 .rdx (by decide), grdx]),
    (by rw [r161 .r8 (by decide), r159 .r8 (by decide), gr8]),
    (by rw [r161 .r9 (by decide), r159 .r9 (by decide), gr9]),
    (by rw [r161 .r11 (by decide), r159 .r11 (by decide), gr11]),
    (by rw [r161 .rsi (by decide), x159]),
    x161,
    (by rw [r161 .r10 (by decide), r159 .r10 (by decide), gr10])⟩

end Lantern.Proofs.X86_64.GetPendingPartialWithdrawals

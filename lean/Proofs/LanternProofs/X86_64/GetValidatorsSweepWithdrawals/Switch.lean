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

def switchLog (e : Env) (_a : Args) : Log := [
    entry e 185 i185,
    entry e 189 i189]

def switchData (_e : Env) (a : Args) : List DataAccess := [
    rd (a.out+32) 8]


theorem runSwitch (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem.read ws next k) (small : ws.size ≤ limit a)
    (h : Ready e a s 185)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (a.prior))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (idx))
    (gr11 : s.regs.get .r11 = addr ((named idx).toNat))
    (grsi : s.regs.get .rsi = addr (sum.toNat)) :
    ∃ t, Ready e a t 192 ∧
      Segment e s t (switchLog e a) (switchData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rdx = addr (a.prior) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (idx) ∧
      t.regs.get .r11 = addr ((named idx).toNat) ∧
      t.regs.get .rsi = addr (sum.toNat) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .r10 = addr (ws.size) := by
  let s185 := s
  have h185 : Ready e a s185 185 := h
  have b185 : s185.mem.read = s.mem.read := rfl
  have hk := pub.done.1
  have read := frame pub small
  generalize st185 : step i185 s185 = s189
  obtain ⟨pc185,l185,df185,m185,d185,r185⟩ := exec185 h185.live st185.symm
  have loc185 : s185.regs.get .r8 + 32 = addr (a.out+32) := by rw [gr8];exact (BitVec.ofNat_add (a.out) 32).symm
  erw [loc185] at d185
  have p185 := single ha h185 i185 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st185.symm
    (xs:=[rd (a.out+32) 8]) (by simp [accessOf,dataAccesses,operandAccess,i185,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc185)
  have h189 : Ready e a s189 189 := h185.move pc185 l185 df185 m185 .r10 (by simp [sysvCalleeSaved])
    r185 (by rw [r185 _ (by decide)];exact h185.slot)
  have x185 : s189.regs.get .r10 = addr (ws.size) := by exact d185.trans (readWord (s:=s185) (outSpan he (off:=32) (by decide) (by decide)).fit (show u64At s185.mem.read (a.out+32) = ws.size from by rw [b185];exact pub.count.2))
  have b189 : s189.mem.read = s.mem.read := by rw [m185]
  generalize st189 : step i189 s189 = s192
  obtain ⟨pc189,l189,df189,m189,d189,r189⟩ := exec189 h189.live st189.symm
  have p189 := single ha h189 i189 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st189.symm (xs:=[]) rfl
  have h192 : Ready e a s192 192 := h189.move pc189 l189 df189 m189 .rcx (by simp [sysvCalleeSaved])
    r189 (by rw [r189 _ (by decide)];exact h189.slot)
  have x189 : s192.regs.get .rcx = addr (a.out) := by rw [d189,r185 .r8 (by decide),gr8]
  have b192 : s192.mem.read = s.mem.read := by rw [m189];exact b189
  exact ⟨_,
    h192,
    (p185.join p189),
    b192,
    (by rw [r189 .rdi (by decide), r185 .rdi (by decide), grdi]),
    (by rw [r189 .rdx (by decide), r185 .rdx (by decide), grdx]),
    (by rw [r189 .r8 (by decide), r185 .r8 (by decide), gr8]),
    (by rw [r189 .r9 (by decide), r185 .r9 (by decide), gr9]),
    (by rw [r189 .r11 (by decide), r185 .r11 (by decide), gr11]),
    (by rw [r189 .rsi (by decide), r185 .rsi (by decide), grsi]),
    x189,
    (by rw [r189 .r10 (by decide), x185])⟩

end Lantern.Proofs.X86_64.GetValidatorsSweepWithdrawals

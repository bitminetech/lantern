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

def switchLog (e : Env) (_a : Args) : Log := [
    entry e 195 i195,
    entry e 199 i199]

def switchData (_e : Env) (a : Args) : List DataAccess := [
    rd (a.out+32) 8]


theorem runSwitch (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem.read ws next k) (small : ws.size ≤ limit a)
    (h : Ready e a s 195)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (a.prior))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (idx))
    (gr11 : s.regs.get .r11 = addr ((named idx).toNat))
    (grsi : s.regs.get .rsi = addr (sum.toNat)) :
    ∃ t, Ready e a t 202 ∧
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
  let s195 := s
  have h195 : Ready e a s195 195 := h
  have b195 : s195.mem.read = s.mem.read := rfl
  have hk := pub.done.1
  have read := frame pub small
  generalize st195 : step i195 s195 = s199
  obtain ⟨pc195,l195,df195,m195,d195,r195⟩ := exec195 h195.live st195.symm
  have loc195 : s195.regs.get .r8 + 32 = addr (a.out+32) := by rw [gr8];exact (BitVec.ofNat_add (a.out) 32).symm
  rw [loc195] at d195
  have p195 := single ha h195 i195 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st195.symm
    (xs:=[rd (a.out+32) 8]) (by simp [accessOf,dataAccesses,operandAccess,i195,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc195)
  have h199 : Ready e a s199 199 := h195.move pc195 l195 df195 m195 .r10 (by simp [sysvCalleeSaved])
    r195 (by rw [r195 _ (by decide)];exact h195.slot)
  have x195 : s199.regs.get .r10 = addr (ws.size) := by exact d195.trans (readWord (s:=s195) (outSpan he (off:=32) (by decide) (by decide)).fit (show u64At s195.mem.read (a.out+32) = ws.size from by rw [b195];exact pub.count.2))
  have b199 : s199.mem.read = s.mem.read := by rw [m195]
  generalize st199 : step i199 s199 = s202
  obtain ⟨pc199,l199,df199,m199,d199,r199⟩ := exec199 h199.live st199.symm
  have p199 := single ha h199 i199 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st199.symm (xs:=[]) rfl
  have h202 : Ready e a s202 202 := h199.move pc199 l199 df199 m199 .rcx (by simp [sysvCalleeSaved])
    r199 (by rw [r199 _ (by decide)];exact h199.slot)
  have x199 : s202.regs.get .rcx = addr (a.out) := by rw [d199,r195 .r8 (by decide),gr8]
  have b202 : s202.mem.read = s.mem.read := by rw [m199];exact b199
  exact ⟨_,
    h202,
    (p195.join p199),
    b202,
    (by rw [r199 .rdi (by decide), r195 .rdi (by decide), grdi]),
    (by rw [r199 .rdx (by decide), r195 .rdx (by decide), grdx]),
    (by rw [r199 .r8 (by decide), r195 .r8 (by decide), gr8]),
    (by rw [r199 .r9 (by decide), r195 .r9 (by decide), gr9]),
    (by rw [r199 .r11 (by decide), r195 .r11 (by decide), gr11]),
    (by rw [r199 .rsi (by decide), r195 .rsi (by decide), grsi]),
    x199,
    (by rw [r199 .r10 (by decide), x195])⟩

end Lantern.Proofs.X86_64.GetBuildersSweepWithdrawals

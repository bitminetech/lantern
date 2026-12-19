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

def paLog (e : Env) (_a : Args) (_j : Nat) : Log := [
    entry e 172 i172,
    entry e 176 i176,
    entry e 179 i179]

def paData (_e : Env) (a : Args) (j : Nat) : List DataAccess := [
    rd (cursor a j+64) 8]


theorem runPA (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem.read ws next k) (small : ws.size ≤ limit a)
    {w : Withdrawal} (row : (prior m a)[j]? = some w)
    (h : Ready e a s 172)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (a.prior))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (idx))
    (gr11 : s.regs.get .r11 = addr ((named idx).toNat))
    (grsi : s.regs.get .rsi = addr (sum.toNat))
    (grcx : s.regs.get .rcx = addr (cursor a j))
    (gr10 : s.regs.get .r10 = addr (n+1)) :
    ∃ t, Ready e a t (if 2^64 ≤ sum.toNat+w.amount.toNat then 431 else 185) ∧
      Segment e s t (paLog e a j) (paData e a j) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rdx = addr (a.prior) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (idx) ∧
      t.regs.get .r11 = addr ((named idx).toNat) ∧
      t.regs.get .rsi = addr (sum.toNat+w.amount.toNat) ∧
      t.regs.get .rcx = addr (cursor a j) ∧
      t.regs.get .r10 = addr (n+1) := by
  let s172 := s
  have h172 : Ready e a s172 172 := h
  have b172 : s172.mem.read = s.mem.read := rfl
  have hk := pub.done.1
  have read := frame pub small
  have ahead := priorRow row
  generalize st172 : step i172 s172 = s176
  obtain ⟨pc172,l172,df172,m172,d172,r172⟩ := exec172 h172.live st172.symm
  have loc172 : s172.regs.get .rcx + 64 = addr (cursor a j+64) := by rw [grcx];exact (BitVec.ofNat_add (cursor a j) 64).symm
  rw [loc172] at d172
  have p172 := single ha h172 i172 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st172.symm
    (xs:=[rd (cursor a j+64) 8]) (by simp [accessOf,dataAccesses,operandAccess,i172,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc172)
  have h176 : Ready e a s176 176 := h172.move pc172 l172 df172 m172 .rax (by simp [sysvCalleeSaved])
    r172 (by rw [r172 _ (by decide)];exact h172.slot)
  have x172 : s176.regs.get .rax = addr (w.amount.toNat) := by exact d172.trans (readWord (s:=s172) (priorAligned he ahead.1 (off:=64) (by decide) (by decide)).fit (show u64At s172.mem.read (cursor a j+64) = w.amount.toNat from by rw [b172];exact (read.read he (priorAligned he ahead.1 (off:=64) (by decide) (by decide)).toInput).trans ahead.2.2))
  have b176 : s176.mem.read = s.mem.read := by rw [m172]
  generalize st176 : step i176 s176 = s179
  obtain ⟨pc176,l176,df176,m176,cf176,d176,r176⟩ := exec176 h176.live st176.symm
  have p176 := single ha h176 i176 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st176.symm (xs:=[]) rfl
  have h179 : Ready e a s179 179 := h176.move pc176 l176 df176 m176 .rsi (by simp [sysvCalleeSaved])
    r176 (by rw [r176 _ (by decide)];exact h176.slot)
  have x176 : s179.regs.get .rsi = addr (sum.toNat+w.amount.toNat) := by rw [d176,r172 .rsi (by decide),grsi,x172];exact (BitVec.ofNat_add sum.toNat w.amount.toNat).symm
  have b179 : s179.mem.read = s.mem.read := by rw [m176];exact b176
  obtain ⟨s185,h185,p179,m179,r179⟩ := branch179 ha h179 (2^64 ≤ sum.toNat+w.amount.toNat) (by
      simp only [Cc.eval,cf176,decide_eq_true_eq];rw [r172 .rsi (by decide),grsi,x172,addrVal (UInt64.toNat_lt _),addrVal (UInt64.toNat_lt _)])
  have b185 : s185.mem.read = s.mem.read := by rw [m179];exact b179
  exact ⟨_,
    h185,
    ((p172.join p176).join p179),
    b185,
    (by rw [r179, r176 .rdi (by decide), r172 .rdi (by decide), grdi]),
    (by rw [r179, r176 .rdx (by decide), r172 .rdx (by decide), grdx]),
    (by rw [r179, r176 .r8 (by decide), r172 .r8 (by decide), gr8]),
    (by rw [r179, r176 .r9 (by decide), r172 .r9 (by decide), gr9]),
    (by rw [r179, r176 .r11 (by decide), r172 .r11 (by decide), gr11]),
    (by rw [r179, x176]),
    (by rw [r179, r176 .rcx (by decide), r172 .rcx (by decide), grcx]),
    (by rw [r179, r176 .r10 (by decide), r172 .r10 (by decide), gr10])⟩

end Lantern.Proofs.X86_64.GetBuildersSweepWithdrawals

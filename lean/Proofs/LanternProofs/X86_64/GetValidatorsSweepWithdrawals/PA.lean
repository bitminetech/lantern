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

def paLog (e : Env) (_a : Args) (_j : Nat) : Log := [
    entry e 162 i162,
    entry e 166 i166,
    entry e 169 i169]

def paData (_e : Env) (a : Args) (j : Nat) : List DataAccess := [
    rd (cursor a j+64) 8]


theorem runPA (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem.read ws next k) (small : ws.size ≤ limit a)
    {w : Withdrawal} (row : (prior m a)[j]? = some w)
    (h : Ready e a s 162)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (a.prior))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (idx))
    (gr11 : s.regs.get .r11 = addr ((named idx).toNat))
    (grsi : s.regs.get .rsi = addr (sum.toNat))
    (grcx : s.regs.get .rcx = addr (cursor a j))
    (gr10 : s.regs.get .r10 = addr (n+1)) :
    ∃ t, Ready e a t (if 2^64 ≤ sum.toNat+w.amount.toNat then 503 else 175) ∧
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
  let s162 := s
  have h162 : Ready e a s162 162 := h
  have b162 : s162.mem.read = s.mem.read := rfl
  have hk := pub.done.1
  have read := frame pub small
  have ahead := priorRow row
  generalize st162 : step i162 s162 = s166
  obtain ⟨pc162,l162,df162,m162,d162,r162⟩ := exec162 h162.live st162.symm
  have loc162 : s162.regs.get .rcx + 64 = addr (cursor a j+64) := by rw [grcx];exact (BitVec.ofNat_add (cursor a j) 64).symm
  erw [loc162] at d162
  have p162 := single ha h162 i162 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st162.symm
    (xs:=[rd (cursor a j+64) 8]) (by simp [accessOf,dataAccesses,operandAccess,i162,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc162)
  have h166 : Ready e a s166 166 := h162.move pc162 l162 df162 m162 .rax (by simp [sysvCalleeSaved])
    r162 (by rw [r162 _ (by decide)];exact h162.slot)
  have x162 : s166.regs.get .rax = addr (w.amount.toNat) := by exact d162.trans (readWord (s:=s162) (priorAligned he ahead.1 (off:=64) (by decide) (by decide)).fit (show u64At s162.mem.read (cursor a j+64) = w.amount.toNat from by rw [b162];exact (read.read he (priorAligned he ahead.1 (off:=64) (by decide) (by decide)).toInput).trans ahead.2.2))
  have b166 : s166.mem.read = s.mem.read := by rw [m162]
  generalize st166 : step i166 s166 = s169
  obtain ⟨pc166,l166,df166,m166,cf166,d166,r166⟩ := exec166 h166.live st166.symm
  have p166 := single ha h166 i166 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st166.symm (xs:=[]) rfl
  have h169 : Ready e a s169 169 := h166.move pc166 l166 df166 m166 .rsi (by simp [sysvCalleeSaved])
    r166 (by rw [r166 _ (by decide)];exact h166.slot)
  have x166 : s169.regs.get .rsi = addr (sum.toNat+w.amount.toNat) := by rw [d166,r162 .rsi (by decide),grsi,x162];exact (BitVec.ofNat_add sum.toNat w.amount.toNat).symm
  have b169 : s169.mem.read = s.mem.read := by rw [m166];exact b166
  obtain ⟨s175,h175,p169,m169,r169⟩ := branch169 ha h169 (2^64 ≤ sum.toNat+w.amount.toNat) (by
      simp only [Cc.eval,cf166,decide_eq_true_eq];rw [r162 .rsi (by decide),grsi,x162,addrVal (UInt64.toNat_lt _),addrVal (UInt64.toNat_lt _)])
  have b175 : s175.mem.read = s.mem.read := by rw [m169];exact b169
  exact ⟨_,
    h175,
    ((p162.join p166).join p169),
    b175,
    (by rw [r169, r166 .rdi (by decide), r162 .rdi (by decide), grdi]),
    (by rw [r169, r166 .rdx (by decide), r162 .rdx (by decide), grdx]),
    (by rw [r169, r166 .r8 (by decide), r162 .r8 (by decide), gr8]),
    (by rw [r169, r166 .r9 (by decide), r162 .r9 (by decide), gr9]),
    (by rw [r169, r166 .r11 (by decide), r162 .r11 (by decide), gr11]),
    (by rw [r169, x166]),
    (by rw [r169, r166 .rcx (by decide), r162 .rcx (by decide), grcx]),
    (by rw [r169, r166 .r10 (by decide), r162 .r10 (by decide), gr10])⟩

end Lantern.Proofs.X86_64.GetValidatorsSweepWithdrawals

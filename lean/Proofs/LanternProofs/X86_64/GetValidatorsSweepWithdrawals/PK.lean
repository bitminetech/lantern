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

def pkLog (e : Env) (_a : Args) (_j : Nat) : Log := [
    entry e 153 i153,
    entry e 157 i157,
    entry e 160 i160]

def pkData (_e : Env) (a : Args) (j : Nat) : List DataAccess := [
    rd (cursor a j+32) 8]


theorem runPK (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem.read ws next k) (small : ws.size ≤ limit a)
    {w : Withdrawal} (row : (prior m a)[j]? = some w)
    (h : Ready e a s 153)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (a.prior))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (idx))
    (gr11 : s.regs.get .r11 = addr ((named idx).toNat))
    (grsi : s.regs.get .rsi = addr (sum.toNat))
    (grcx : s.regs.get .rcx = addr (cursor a j))
    (gr10 : s.regs.get .r10 = addr (n+1)) :
    ∃ t, Ready e a t (if w.validatorIndex ≠ named idx then 175 else 162) ∧
      Segment e s t (pkLog e a j) (pkData e a j) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rdx = addr (a.prior) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (idx) ∧
      t.regs.get .r11 = addr ((named idx).toNat) ∧
      t.regs.get .rsi = addr (sum.toNat) ∧
      t.regs.get .rcx = addr (cursor a j) ∧
      t.regs.get .r10 = addr (n+1) := by
  let s153 := s
  have h153 : Ready e a s153 153 := h
  have b153 : s153.mem.read = s.mem.read := rfl
  have hk := pub.done.1
  have read := frame pub small
  have ahead := priorRow row
  generalize st153 : step i153 s153 = s157
  obtain ⟨pc153,l153,df153,m153,d153,r153⟩ := exec153 h153.live st153.symm
  have loc153 : s153.regs.get .rcx + 32 = addr (cursor a j+32) := by rw [grcx];exact (BitVec.ofNat_add (cursor a j) 32).symm
  erw [loc153] at d153
  have p153 := single ha h153 i153 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st153.symm
    (xs:=[rd (cursor a j+32) 8]) (by simp [accessOf,dataAccesses,operandAccess,i153,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc153)
  have h157 : Ready e a s157 157 := h153.move pc153 l153 df153 m153 .rax (by simp [sysvCalleeSaved])
    r153 (by rw [r153 _ (by decide)];exact h153.slot)
  have x153 : s157.regs.get .rax = addr (w.validatorIndex.toNat) := by exact d153.trans (readWord (s:=s153) (priorAligned he ahead.1 (off:=32) (by decide) (by decide)).fit (show u64At s153.mem.read (cursor a j+32) = w.validatorIndex.toNat from by rw [b153];exact (read.read he (priorAligned he ahead.1 (off:=32) (by decide) (by decide)).toInput).trans ahead.2.1))
  have b157 : s157.mem.read = s.mem.read := by rw [m153]
  generalize st157 : step i157 s157 = s160
  obtain ⟨pc157,l157,df157,m157,cf157,zf157,r157⟩ := exec157 h157.live st157.symm
  have p157 := single ha h157 i157 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st157.symm (xs:=[]) rfl
  have h160 : Ready e a s160 160 := h157.store pc157 l157 df157 r157 (by unfold Frame;rw [m157];exact h157.frame) rfl
  have b160 : s160.mem.read = s.mem.read := by rw [m157];exact b157
  obtain ⟨s162,h162,p160,m160,r160⟩ := branch160 ha h160 (w.validatorIndex ≠ named idx) (by
      rw [show Cc.eval .ne s160.flags = !s160.flags.zf from rfl,zf157,x153,r153 .r11 (by decide),gr11];rw [different];exact tags _ _)
  have b162 : s162.mem.read = s.mem.read := by rw [m160];exact b160
  exact ⟨_,
    h162,
    ((p153.join p157).join p160),
    b162,
    (by rw [r160, r157, r153 .rdi (by decide), grdi]),
    (by rw [r160, r157, r153 .rdx (by decide), grdx]),
    (by rw [r160, r157, r153 .r8 (by decide), gr8]),
    (by rw [r160, r157, r153 .r9 (by decide), gr9]),
    (by rw [r160, r157, r153 .r11 (by decide), gr11]),
    (by rw [r160, r157, r153 .rsi (by decide), grsi]),
    (by rw [r160, r157, r153 .rcx (by decide), grcx]),
    (by rw [r160, r157, r153 .r10 (by decide), gr10])⟩

end Lantern.Proofs.X86_64.GetValidatorsSweepWithdrawals

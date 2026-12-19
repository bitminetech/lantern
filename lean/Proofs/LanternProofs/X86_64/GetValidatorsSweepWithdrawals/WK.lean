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

def wkLog (e : Env) (_a : Args) (_j : Nat) : Log := [
    entry e 197 i197,
    entry e 201 i201,
    entry e 204 i204]

def wkData (_e : Env) (a : Args) (j : Nat) : List DataAccess := [
    rd (dest a j+48) 8]


theorem runWK (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem.read ws next k) (small : ws.size ≤ limit a)
    {w : Withdrawal} (row : ws[j]? = some w)
    (h : Ready e a s 197)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (a.prior))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (idx))
    (gr11 : s.regs.get .r11 = addr ((named idx).toNat))
    (grsi : s.regs.get .rsi = addr (sum.toNat))
    (grcx : s.regs.get .rcx = addr (dest a j))
    (gr10 : s.regs.get .r10 = addr (n+1)) :
    ∃ t, Ready e a t (if w.validatorIndex ≠ named idx then 219 else 206) ∧
      Segment e s t (wkLog e a j) (wkData e a j) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rdx = addr (a.prior) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (idx) ∧
      t.regs.get .r11 = addr ((named idx).toNat) ∧
      t.regs.get .rsi = addr (sum.toNat) ∧
      t.regs.get .rcx = addr (dest a j) ∧
      t.regs.get .r10 = addr (n+1) := by
  let s197 := s
  have h197 : Ready e a s197 197 := h
  have b197 : s197.mem.read = s.mem.read := rfl
  have hk := pub.done.1
  have read := frame pub small
  have ahead := publishedRow pub row
  generalize st197 : step i197 s197 = s201
  obtain ⟨pc197,l197,df197,m197,d197,r197⟩ := exec197 h197.live st197.symm
  have loc197 : s197.regs.get .rcx + 48 = addr (dest a j+48) := by rw [grcx];exact (BitVec.ofNat_add (dest a j) 48).symm
  erw [loc197] at d197
  have p197 := single ha h197 i197 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st197.symm
    (xs:=[rd (dest a j+48) 8]) (by simp [accessOf,dataAccesses,operandAccess,i197,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc197)
  have h201 : Ready e a s201 201 := h197.move pc197 l197 df197 m197 .rax (by simp [sysvCalleeSaved])
    r197 (by rw [r197 _ (by decide)];exact h197.slot)
  have x197 : s201.regs.get .rax = addr (w.validatorIndex.toNat) := by exact d197.trans (readWord (s:=s197) (destSpan he (i:=j) (Nat.lt_of_lt_of_le ahead.1 small) (n:=8) (off:=48) (by decide) (by decide)).fit (show u64At s197.mem.read (dest a j+48) = w.validatorIndex.toNat from by rw [b197];exact ahead.2.1))
  have b201 : s201.mem.read = s.mem.read := by rw [m197]
  generalize st201 : step i201 s201 = s204
  obtain ⟨pc201,l201,df201,m201,cf201,zf201,r201⟩ := exec201 h201.live st201.symm
  have p201 := single ha h201 i201 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st201.symm (xs:=[]) rfl
  have h204 : Ready e a s204 204 := h201.store pc201 l201 df201 r201 (by unfold Frame;rw [m201];exact h201.frame) rfl
  have b204 : s204.mem.read = s.mem.read := by rw [m201];exact b201
  obtain ⟨s206,h206,p204,m204,r204⟩ := branch204 ha h204 (w.validatorIndex ≠ named idx) (by
      rw [show Cc.eval .ne s204.flags = !s204.flags.zf from rfl,zf201,x197,r197 .r11 (by decide),gr11];rw [different];exact tags _ _)
  have b206 : s206.mem.read = s.mem.read := by rw [m204];exact b204
  exact ⟨_,
    h206,
    ((p197.join p201).join p204),
    b206,
    (by rw [r204, r201, r197 .rdi (by decide), grdi]),
    (by rw [r204, r201, r197 .rdx (by decide), grdx]),
    (by rw [r204, r201, r197 .r8 (by decide), gr8]),
    (by rw [r204, r201, r197 .r9 (by decide), gr9]),
    (by rw [r204, r201, r197 .r11 (by decide), gr11]),
    (by rw [r204, r201, r197 .rsi (by decide), grsi]),
    (by rw [r204, r201, r197 .rcx (by decide), grcx]),
    (by rw [r204, r201, r197 .r10 (by decide), gr10])⟩

end Lantern.Proofs.X86_64.GetValidatorsSweepWithdrawals

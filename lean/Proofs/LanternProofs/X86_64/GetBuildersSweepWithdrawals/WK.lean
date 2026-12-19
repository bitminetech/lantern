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

def wkLog (e : Env) (_a : Args) (_j : Nat) : Log := [
    entry e 207 i207,
    entry e 211 i211,
    entry e 214 i214]

def wkData (_e : Env) (a : Args) (j : Nat) : List DataAccess := [
    rd (dest a j+48) 8]


theorem runWK (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem.read ws next k) (small : ws.size ≤ limit a)
    {w : Withdrawal} (row : ws[j]? = some w)
    (h : Ready e a s 207)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (a.prior))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (idx))
    (gr11 : s.regs.get .r11 = addr ((named idx).toNat))
    (grsi : s.regs.get .rsi = addr (sum.toNat))
    (grcx : s.regs.get .rcx = addr (dest a j))
    (gr10 : s.regs.get .r10 = addr (n+1)) :
    ∃ t, Ready e a t (if w.validatorIndex ≠ named idx then 229 else 216) ∧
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
  let s207 := s
  have h207 : Ready e a s207 207 := h
  have b207 : s207.mem.read = s.mem.read := rfl
  have hk := pub.done.1
  have read := frame pub small
  have ahead := publishedRow pub row
  generalize st207 : step i207 s207 = s211
  obtain ⟨pc207,l207,df207,m207,d207,r207⟩ := exec207 h207.live st207.symm
  have loc207 : s207.regs.get .rcx + 48 = addr (dest a j+48) := by rw [grcx];exact (BitVec.ofNat_add (dest a j) 48).symm
  rw [loc207] at d207
  have p207 := single ha h207 i207 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st207.symm
    (xs:=[rd (dest a j+48) 8]) (by simp [accessOf,dataAccesses,operandAccess,i207,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc207)
  have h211 : Ready e a s211 211 := h207.move pc207 l207 df207 m207 .rax (by simp [sysvCalleeSaved])
    r207 (by rw [r207 _ (by decide)];exact h207.slot)
  have x207 : s211.regs.get .rax = addr (w.validatorIndex.toNat) := by exact d207.trans (readWord (s:=s207) (destSpan he (i:=j) (Nat.lt_of_lt_of_le ahead.1 small) (n:=8) (off:=48) (by decide) (by decide)).fit (show u64At s207.mem.read (dest a j+48) = w.validatorIndex.toNat from by rw [b207];exact ahead.2.1))
  have b211 : s211.mem.read = s.mem.read := by rw [m207]
  generalize st211 : step i211 s211 = s214
  obtain ⟨pc211,l211,df211,m211,cf211,zf211,r211⟩ := exec211 h211.live st211.symm
  have p211 := single ha h211 i211 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st211.symm (xs:=[]) rfl
  have h214 : Ready e a s214 214 := h211.store pc211 l211 df211 r211 (by unfold Frame;rw [m211];exact h211.frame) rfl
  have b214 : s214.mem.read = s.mem.read := by rw [m211];exact b211
  obtain ⟨s216,h216,p214,m214,r214⟩ := branch214 ha h214 (w.validatorIndex ≠ named idx) (by
      rw [show Cc.eval .ne s214.flags = !s214.flags.zf from rfl,zf211,x207,r207 .r11 (by decide),gr11];rw [different];exact tags _ _)
  have b216 : s216.mem.read = s.mem.read := by rw [m214];exact b214
  exact ⟨_,
    h216,
    ((p207.join p211).join p214),
    b216,
    (by rw [r214, r211, r207 .rdi (by decide), grdi]),
    (by rw [r214, r211, r207 .rdx (by decide), grdx]),
    (by rw [r214, r211, r207 .r8 (by decide), gr8]),
    (by rw [r214, r211, r207 .r9 (by decide), gr9]),
    (by rw [r214, r211, r207 .r11 (by decide), gr11]),
    (by rw [r214, r211, r207 .rsi (by decide), grsi]),
    (by rw [r214, r211, r207 .rcx (by decide), grcx]),
    (by rw [r214, r211, r207 .r10 (by decide), gr10])⟩

end Lantern.Proofs.X86_64.GetBuildersSweepWithdrawals

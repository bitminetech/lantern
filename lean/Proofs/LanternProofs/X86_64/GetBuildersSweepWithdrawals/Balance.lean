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

def balanceLog (e : Env) (_a : Args) (_idx : Nat) : Log := [
    entry e 279 i279,
    entry e 283 i283,
    entry e 286 i286]

def balanceData (_e : Env) (a : Args) (idx : Nat) : List DataAccess := [
    rd (source a idx+72) 8]


theorem runBalance (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem.read ws next k) (small : ws.size ≤ limit a)
    (hi : idx < a.builders)
    (h : Ready e a s 279)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (a.prior))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (idx))
    (gr11 : s.regs.get .r11 = addr ((named idx).toNat))
    (grsi : s.regs.get .rsi = addr (sum.toNat))
    (grcx : s.regs.get .rcx = addr (source a idx)) :
    ∃ t, Ready e a t (if balance m a idx ≤ sum.toNat then 377 else 288) ∧
      Segment e s t (balanceLog e a idx) (balanceData e a idx) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rdx = addr (a.prior) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (idx) ∧
      t.regs.get .r11 = addr ((named idx).toNat) ∧
      t.regs.get .rsi = addr (sum.toNat) ∧
      t.regs.get .rcx = addr (source a idx) ∧
      t.regs.get .rax = addr (balance m a idx) := by
  let s279 := s
  have h279 : Ready e a s279 279 := h
  have b279 : s279.mem.read = s.mem.read := rfl
  have hk := pub.done.1
  have read := frame pub small
  generalize st279 : step i279 s279 = s283
  obtain ⟨pc279,l279,df279,m279,d279,r279⟩ := exec279 h279.live st279.symm
  have loc279 : s279.regs.get .rcx + 72 = addr (source a idx+72) := by rw [grcx];exact (BitVec.ofNat_add (source a idx) 72).symm
  rw [loc279] at d279
  have p279 := single ha h279 i279 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st279.symm
    (xs:=[rd (source a idx+72) 8]) (by simp [accessOf,dataAccesses,operandAccess,i279,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc279)
  have h283 : Ready e a s283 283 := h279.move pc279 l279 df279 m279 .rax (by simp [sysvCalleeSaved])
    r279 (by rw [r279 _ (by decide)];exact h279.slot)
  have x279 : s283.regs.get .rax = addr (balance m a idx) := by exact d279.trans (readWord (s:=s279) (itemAligned he hi (off:=72) (by decide) (by decide)).fit (show u64At s279.mem.read (source a idx+72) = balance m a idx from by rw [b279];exact (read.read he (itemAligned he hi (off:=72) (by decide) (by decide)).toInput).trans rfl))
  have b283 : s283.mem.read = s.mem.read := by rw [m279]
  generalize st283 : step i283 s283 = s286
  obtain ⟨pc283,l283,df283,m283,cf283,zf283,r283⟩ := exec283 h283.live st283.symm
  have p283 := single ha h283 i283 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st283.symm (xs:=[]) rfl
  have h286 : Ready e a s286 286 := h283.store pc283 l283 df283 r283 (by unfold Frame;rw [m283];exact h283.frame) rfl
  have b286 : s286.mem.read = s.mem.read := by rw [m283];exact b283
  obtain ⟨s288,h288,p286,m286,r286⟩ := branch286 ha h286 (balance m a idx ≤ sum.toNat) (by
      simp [Cc.eval,cf283];rw [r279 .rsi (by decide),grsi,addrVal (UInt64.toNat_lt _),x279,addrVal (show balance m a idx < 2^64 from GetIndexForNewBuilder.u64At_lt _ _)])
  have b288 : s288.mem.read = s.mem.read := by rw [m286];exact b286
  exact ⟨_,
    h288,
    ((p279.join p283).join p286),
    b288,
    (by rw [r286, r283, r279 .rdi (by decide), grdi]),
    (by rw [r286, r283, r279 .rdx (by decide), grdx]),
    (by rw [r286, r283, r279 .r8 (by decide), gr8]),
    (by rw [r286, r283, r279 .r9 (by decide), gr9]),
    (by rw [r286, r283, r279 .r11 (by decide), gr11]),
    (by rw [r286, r283, r279 .rsi (by decide), grsi]),
    (by rw [r286, r283, r279 .rcx (by decide), grcx]),
    (by rw [r286, r283, x279])⟩

end Lantern.Proofs.X86_64.GetBuildersSweepWithdrawals

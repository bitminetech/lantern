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

def address2Log (e : Env) (_a : Args) (_idx : Nat) (_pos : Nat) : Log := [
    entry e 358 i358,
    entry e 361 i361]

def address2Data (_e : Env) (a : Args) (idx : Nat) (pos : Nat) : List DataAccess := [
    rd (source a idx+65) 4,
    wr (dest a pos+72) 8]


theorem runAddress2 (ha : admitted e m a) (he : Entry m a)
    {pos : Nat} (space : pos < limit a)
    (hi : idx < a.builders) (read : Lantern.Proofs.GetBuildersSweepWithdrawals.Frame m a s.mem.read)
    (h : Ready e a s 358)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (a.prior))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (idx))
    (grcx : s.regs.get .rcx = addr (source a idx))
    (gr10 : s.regs.get .r10 = addr (dest a pos)) :
    ∃ t, Ready e a t 365 ∧
      Segment e s t (address2Log e a idx pos) (address2Data e a idx pos) ∧
      Lantern.Reference.ForkDataRoot.Wrote s.mem.read t.mem.read (dest a pos+72) 8 (readLE m (source a idx+65) 4) ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rdx = addr (a.prior) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (idx) := by
  let s358 := s
  have h358 : Ready e a s358 358 := h
  have b358 : s358.mem.read = s.mem.read := rfl
  generalize st358 : step i358 s358 = s361
  obtain ⟨pc358,l358,df358,m358,d358,r358⟩ := exec358 h358.live st358.symm
  have loc358 : s358.regs.get .rcx + 65 = addr (source a idx+65) := by rw [grcx];exact (BitVec.ofNat_add (source a idx) 65).symm
  rw [loc358] at d358
  have p358 := single ha h358 i358 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st358.symm
    (xs:=[rd (source a idx+65) 4]) (by simp [accessOf,dataAccesses,operandAccess,i358,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc358)
  have h361 : Ready e a s361 361 := h358.move pc358 l358 df358 m358 .rax (by simp [sysvCalleeSaved])
    r358 (by rw [r358 _ (by decide)];exact h358.slot)
  have x358 : s361.regs.get .rax = addr (readLE m (source a idx+65) 4) := by exact d358.trans (readPart (s:=s358) (itemSpan he hi (off:=65) (n:=4) (by decide)).fit (show readLE s358.mem.read (source a idx+65) 4 = readLE m (source a idx+65) 4 from by rw [b358];exact read.read he (itemSpan he hi (off:=65) (n:=4) (by decide))))
  have b361 : s361.mem.read = s.mem.read := by rw [m358]
  generalize st361 : step i361 s361 = s365
  obtain ⟨pc361,l361,df361,m361,r361⟩ := exec361 h361.live st361.symm
  have loc361 : s361.regs.get .r10 + 72 = addr (dest a pos+72) := by rw [r358 .r10 (by decide),gr10];exact (BitVec.ofNat_add (dest a pos) 72).symm
  rw [loc361] at m361
  have p361 := single ha h361 i361 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st361.symm
    (xs:=[wr (dest a pos+72) 8]) (by simp [accessOf,dataAccesses,operandAccess,i361,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc361)
  obtain ⟨fr361,data361,same361⟩ := publish (t:=s365) h361.frame (destSpan he space (off:=72) (n:=8) (by decide) (by decide)).fit
    (destSpan he space (off:=72) (n:=8) (by decide) (by decide)).wr (n:=readLE m (source a idx+65) 4) (fourLt _ _) (by rw [m361,x358])
  have wr361 : Wrote s361.mem.read s365.mem.read (dest a pos+72) 8 (readLE m (source a idx+65) 4) := ⟨data361.2,same361⟩
  have h365 : Ready e a s365 365 := h361.store pc361 l361 df361 r361 fr361 rfl
  rw [b361] at wr361
  have b365 := wr361
  exact ⟨_,
    h365,
    (p358.join p361),
    b365,
    (by rw [r361, r358 .rdi (by decide), grdi]),
    (by rw [r361, r358 .rdx (by decide), grdx]),
    (by rw [r361, r358 .r8 (by decide), gr8]),
    (by rw [r361, r358 .r9 (by decide), gr9])⟩

end Lantern.Proofs.X86_64.GetBuildersSweepWithdrawals

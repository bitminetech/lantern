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

def address0Log (e : Env) (_a : Args) (_idx : Nat) (_pos : Nat) : Log := [
    entry e 414 i414,
    entry e 418 i418]

def address0Data (_e : Env) (a : Args) (idx : Nat) (pos : Nat) : List DataAccess := [
    rd (source a idx+60) 8,
    wr (dest a pos+56) 8]


theorem runAddress0 (ha : admitted e m a) (he : Entry m a)
    {pos : Nat} (space : pos < limit a)
    (hi : idx < a.validators) (read : Lantern.Proofs.GetValidatorsSweepWithdrawals.Frame m a s.mem.read)
    (h : Ready e a s 414)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (a.prior))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (idx))
    (grcx : s.regs.get .rcx = addr (source a idx))
    (gr10 : s.regs.get .r10 = addr (dest a pos)) :
    ∃ t, Ready e a t 422 ∧
      Segment e s t (address0Log e a idx pos) (address0Data e a idx pos) ∧
      Lantern.Reference.ForkDataRoot.Wrote s.mem.read t.mem.read (dest a pos+56) 8 (readLE m (source a idx+60) 8) ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rdx = addr (a.prior) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (idx) ∧
      t.regs.get .rcx = addr (source a idx) ∧
      t.regs.get .r10 = addr (dest a pos) := by
  let s414 := s
  have h414 : Ready e a s414 414 := h
  have b414 : s414.mem.read = s.mem.read := rfl
  generalize st414 : step i414 s414 = s418
  obtain ⟨pc414,l414,df414,m414,d414,r414⟩ := exec414 h414.live st414.symm
  have loc414 : s414.regs.get .rcx + 60 = addr (source a idx+60) := by rw [grcx];exact (BitVec.ofNat_add (source a idx) 60).symm
  rw [loc414] at d414
  have p414 := single ha h414 i414 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st414.symm
    (xs:=[rd (source a idx+60) 8]) (by simp [accessOf,dataAccesses,operandAccess,i414,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc414)
  have h418 : Ready e a s418 418 := h414.move pc414 l414 df414 m414 .rax (by simp [sysvCalleeSaved])
    r414 (by rw [r414 _ (by decide)];exact h414.slot)
  have x414 : s418.regs.get .rax = addr (readLE m (source a idx+60) 8) := by exact d414.trans (readWord (s:=s414) (itemSpan he hi (off:=60) (n:=8) (by decide)).fit (show u64At s414.mem.read (source a idx+60) = readLE m (source a idx+60) 8 from by rw [b414];exact read.read he (itemSpan he hi (off:=60) (n:=8) (by decide))))
  have b418 : s418.mem.read = s.mem.read := by rw [m414]
  generalize st418 : step i418 s418 = s422
  obtain ⟨pc418,l418,df418,m418,r418⟩ := exec418 h418.live st418.symm
  have loc418 : s418.regs.get .r10 + 56 = addr (dest a pos+56) := by rw [r414 .r10 (by decide),gr10];exact (BitVec.ofNat_add (dest a pos) 56).symm
  rw [loc418] at m418
  have p418 := single ha h418 i418 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st418.symm
    (xs:=[wr (dest a pos+56) 8]) (by simp [accessOf,dataAccesses,operandAccess,i418,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc418)
  obtain ⟨fr418,data418,same418⟩ := publish (t:=s422) h418.frame (destSpan he space (off:=56) (n:=8) (by decide) (by decide)).fit
    (destSpan he space (off:=56) (n:=8) (by decide) (by decide)).wr (n:=readLE m (source a idx+60) 8) (GetIndexForNewBuilder.u64At_lt _ _) (by rw [m418,x414])
  have wr418 : Wrote s418.mem.read s422.mem.read (dest a pos+56) 8 (readLE m (source a idx+60) 8) := ⟨data418.2,same418⟩
  have h422 : Ready e a s422 422 := h418.store pc418 l418 df418 r418 fr418 rfl
  rw [b418] at wr418
  have b422 := wr418
  exact ⟨_,
    h422,
    (p414.join p418),
    b422,
    (by rw [r418, r414 .rdi (by decide), grdi]),
    (by rw [r418, r414 .rdx (by decide), grdx]),
    (by rw [r418, r414 .r8 (by decide), gr8]),
    (by rw [r418, r414 .r9 (by decide), gr9]),
    (by rw [r418, r414 .rcx (by decide), grcx]),
    (by rw [r418, r414 .r10 (by decide), gr10])⟩

end Lantern.Proofs.X86_64.GetValidatorsSweepWithdrawals

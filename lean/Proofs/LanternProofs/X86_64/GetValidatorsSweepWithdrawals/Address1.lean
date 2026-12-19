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

def address1Log (e : Env) (_a : Args) (_idx : Nat) (_pos : Nat) : Log := [
    entry e 422 i422,
    entry e 426 i426]

def address1Data (_e : Env) (a : Args) (idx : Nat) (pos : Nat) : List DataAccess := [
    rd (source a idx+68) 8,
    wr (dest a pos+64) 8]


theorem runAddress1 (ha : admitted e m a) (he : Entry m a)
    {pos : Nat} (space : pos < limit a)
    (hi : idx < a.validators) (read : Lantern.Proofs.GetValidatorsSweepWithdrawals.Frame m a s.mem.read)
    (h : Ready e a s 422)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (a.prior))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (idx))
    (grcx : s.regs.get .rcx = addr (source a idx))
    (gr10 : s.regs.get .r10 = addr (dest a pos)) :
    ∃ t, Ready e a t 430 ∧
      Segment e s t (address1Log e a idx pos) (address1Data e a idx pos) ∧
      Lantern.Reference.ForkDataRoot.Wrote s.mem.read t.mem.read (dest a pos+64) 8 (readLE m (source a idx+68) 8) ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rdx = addr (a.prior) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (idx) ∧
      t.regs.get .rcx = addr (source a idx) ∧
      t.regs.get .r10 = addr (dest a pos) := by
  let s422 := s
  have h422 : Ready e a s422 422 := h
  have b422 : s422.mem.read = s.mem.read := rfl
  generalize st422 : step i422 s422 = s426
  obtain ⟨pc422,l422,df422,m422,d422,r422⟩ := exec422 h422.live st422.symm
  have loc422 : s422.regs.get .rcx + 68 = addr (source a idx+68) := by rw [grcx];exact (BitVec.ofNat_add (source a idx) 68).symm
  rw [loc422] at d422
  have p422 := single ha h422 i422 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st422.symm
    (xs:=[rd (source a idx+68) 8]) (by simp [accessOf,dataAccesses,operandAccess,i422,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc422)
  have h426 : Ready e a s426 426 := h422.move pc422 l422 df422 m422 .rax (by simp [sysvCalleeSaved])
    r422 (by rw [r422 _ (by decide)];exact h422.slot)
  have x422 : s426.regs.get .rax = addr (readLE m (source a idx+68) 8) := by exact d422.trans (readWord (s:=s422) (itemSpan he hi (off:=68) (n:=8) (by decide)).fit (show u64At s422.mem.read (source a idx+68) = readLE m (source a idx+68) 8 from by rw [b422];exact read.read he (itemSpan he hi (off:=68) (n:=8) (by decide))))
  have b426 : s426.mem.read = s.mem.read := by rw [m422]
  generalize st426 : step i426 s426 = s430
  obtain ⟨pc426,l426,df426,m426,r426⟩ := exec426 h426.live st426.symm
  have loc426 : s426.regs.get .r10 + 64 = addr (dest a pos+64) := by rw [r422 .r10 (by decide),gr10];exact (BitVec.ofNat_add (dest a pos) 64).symm
  rw [loc426] at m426
  have p426 := single ha h426 i426 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st426.symm
    (xs:=[wr (dest a pos+64) 8]) (by simp [accessOf,dataAccesses,operandAccess,i426,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc426)
  obtain ⟨fr426,data426,same426⟩ := publish (t:=s430) h426.frame (destSpan he space (off:=64) (n:=8) (by decide) (by decide)).fit
    (destSpan he space (off:=64) (n:=8) (by decide) (by decide)).wr (n:=readLE m (source a idx+68) 8) (GetIndexForNewBuilder.u64At_lt _ _) (by rw [m426,x422])
  have wr426 : Wrote s426.mem.read s430.mem.read (dest a pos+64) 8 (readLE m (source a idx+68) 8) := ⟨data426.2,same426⟩
  have h430 : Ready e a s430 430 := h426.store pc426 l426 df426 r426 fr426 rfl
  rw [b426] at wr426
  have b430 := wr426
  exact ⟨_,
    h430,
    (p422.join p426),
    b430,
    (by rw [r426, r422 .rdi (by decide), grdi]),
    (by rw [r426, r422 .rdx (by decide), grdx]),
    (by rw [r426, r422 .r8 (by decide), gr8]),
    (by rw [r426, r422 .r9 (by decide), gr9]),
    (by rw [r426, r422 .rcx (by decide), grcx]),
    (by rw [r426, r422 .r10 (by decide), gr10])⟩

end Lantern.Proofs.X86_64.GetValidatorsSweepWithdrawals

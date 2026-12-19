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

def address2Log (e : Env) (_a : Args) (_idx : Nat) (_pos : Nat) : Log := [
    entry e 430 i430,
    entry e 433 i433]

def address2Data (_e : Env) (a : Args) (idx : Nat) (pos : Nat) : List DataAccess := [
    rd (source a idx+76) 4,
    wr (dest a pos+72) 8]


theorem runAddress2 (ha : admitted e m a) (he : Entry m a)
    {pos : Nat} (space : pos < limit a)
    (hi : idx < a.validators) (read : Lantern.Proofs.GetValidatorsSweepWithdrawals.Frame m a s.mem.read)
    (h : Ready e a s 430)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (a.prior))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (idx))
    (grcx : s.regs.get .rcx = addr (source a idx))
    (gr10 : s.regs.get .r10 = addr (dest a pos)) :
    ∃ t, Ready e a t 437 ∧
      Segment e s t (address2Log e a idx pos) (address2Data e a idx pos) ∧
      Lantern.Reference.ForkDataRoot.Wrote s.mem.read t.mem.read (dest a pos+72) 8 (readLE m (source a idx+76) 4) ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rdx = addr (a.prior) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (idx) := by
  let s430 := s
  have h430 : Ready e a s430 430 := h
  have b430 : s430.mem.read = s.mem.read := rfl
  generalize st430 : step i430 s430 = s433
  obtain ⟨pc430,l430,df430,m430,d430,r430⟩ := exec430 h430.live st430.symm
  have loc430 : s430.regs.get .rcx + 76 = addr (source a idx+76) := by rw [grcx];exact (BitVec.ofNat_add (source a idx) 76).symm
  rw [loc430] at d430
  have p430 := single ha h430 i430 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st430.symm
    (xs:=[rd (source a idx+76) 4]) (by simp [accessOf,dataAccesses,operandAccess,i430,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc430)
  have h433 : Ready e a s433 433 := h430.move pc430 l430 df430 m430 .rax (by simp [sysvCalleeSaved])
    r430 (by rw [r430 _ (by decide)];exact h430.slot)
  have x430 : s433.regs.get .rax = addr (readLE m (source a idx+76) 4) := by exact d430.trans (readPart (s:=s430) (itemSpan he hi (off:=76) (n:=4) (by decide)).fit (show readLE s430.mem.read (source a idx+76) 4 = readLE m (source a idx+76) 4 from by rw [b430];exact read.read he (itemSpan he hi (off:=76) (n:=4) (by decide))))
  have b433 : s433.mem.read = s.mem.read := by rw [m430]
  generalize st433 : step i433 s433 = s437
  obtain ⟨pc433,l433,df433,m433,r433⟩ := exec433 h433.live st433.symm
  have loc433 : s433.regs.get .r10 + 72 = addr (dest a pos+72) := by rw [r430 .r10 (by decide),gr10];exact (BitVec.ofNat_add (dest a pos) 72).symm
  rw [loc433] at m433
  have p433 := single ha h433 i433 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st433.symm
    (xs:=[wr (dest a pos+72) 8]) (by simp [accessOf,dataAccesses,operandAccess,i433,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc433)
  obtain ⟨fr433,data433,same433⟩ := publish (t:=s437) h433.frame (destSpan he space (off:=72) (n:=8) (by decide) (by decide)).fit
    (destSpan he space (off:=72) (n:=8) (by decide) (by decide)).wr (n:=readLE m (source a idx+76) 4) (fourLt _ _) (by rw [m433,x430])
  have wr433 : Wrote s433.mem.read s437.mem.read (dest a pos+72) 8 (readLE m (source a idx+76) 4) := ⟨data433.2,same433⟩
  have h437 : Ready e a s437 437 := h433.store pc433 l433 df433 r433 fr433 rfl
  rw [b433] at wr433
  have b437 := wr433
  exact ⟨_,
    h437,
    (p430.join p433),
    b437,
    (by rw [r433, r430 .rdi (by decide), grdi]),
    (by rw [r433, r430 .rdx (by decide), grdx]),
    (by rw [r433, r430 .r8 (by decide), gr8]),
    (by rw [r433, r430 .r9 (by decide), gr9])⟩

end Lantern.Proofs.X86_64.GetValidatorsSweepWithdrawals

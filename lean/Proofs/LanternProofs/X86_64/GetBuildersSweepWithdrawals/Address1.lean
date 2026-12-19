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

def address1Log (e : Env) (_a : Args) (_idx : Nat) (_pos : Nat) : Log := [
    entry e 350 i350,
    entry e 354 i354]

def address1Data (_e : Env) (a : Args) (idx : Nat) (pos : Nat) : List DataAccess := [
    rd (source a idx+57) 8,
    wr (dest a pos+64) 8]


theorem runAddress1 (ha : admitted e m a) (he : Entry m a)
    {pos : Nat} (space : pos < limit a)
    (hi : idx < a.builders) (read : Lantern.Proofs.GetBuildersSweepWithdrawals.Frame m a s.mem.read)
    (h : Ready e a s 350)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (a.prior))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (idx))
    (grcx : s.regs.get .rcx = addr (source a idx))
    (gr10 : s.regs.get .r10 = addr (dest a pos)) :
    ∃ t, Ready e a t 358 ∧
      Segment e s t (address1Log e a idx pos) (address1Data e a idx pos) ∧
      Lantern.Reference.ForkDataRoot.Wrote s.mem.read t.mem.read (dest a pos+64) 8 (readLE m (source a idx+57) 8) ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rdx = addr (a.prior) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (idx) ∧
      t.regs.get .rcx = addr (source a idx) ∧
      t.regs.get .r10 = addr (dest a pos) := by
  let s350 := s
  have h350 : Ready e a s350 350 := h
  have b350 : s350.mem.read = s.mem.read := rfl
  generalize st350 : step i350 s350 = s354
  obtain ⟨pc350,l350,df350,m350,d350,r350⟩ := exec350 h350.live st350.symm
  have loc350 : s350.regs.get .rcx + 57 = addr (source a idx+57) := by rw [grcx];exact (BitVec.ofNat_add (source a idx) 57).symm
  rw [loc350] at d350
  have p350 := single ha h350 i350 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st350.symm
    (xs:=[rd (source a idx+57) 8]) (by simp [accessOf,dataAccesses,operandAccess,i350,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc350)
  have h354 : Ready e a s354 354 := h350.move pc350 l350 df350 m350 .rax (by simp [sysvCalleeSaved])
    r350 (by rw [r350 _ (by decide)];exact h350.slot)
  have x350 : s354.regs.get .rax = addr (readLE m (source a idx+57) 8) := by exact d350.trans (readWord (s:=s350) (itemSpan he hi (off:=57) (n:=8) (by decide)).fit (show u64At s350.mem.read (source a idx+57) = readLE m (source a idx+57) 8 from by rw [b350];exact read.read he (itemSpan he hi (off:=57) (n:=8) (by decide))))
  have b354 : s354.mem.read = s.mem.read := by rw [m350]
  generalize st354 : step i354 s354 = s358
  obtain ⟨pc354,l354,df354,m354,r354⟩ := exec354 h354.live st354.symm
  have loc354 : s354.regs.get .r10 + 64 = addr (dest a pos+64) := by rw [r350 .r10 (by decide),gr10];exact (BitVec.ofNat_add (dest a pos) 64).symm
  rw [loc354] at m354
  have p354 := single ha h354 i354 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st354.symm
    (xs:=[wr (dest a pos+64) 8]) (by simp [accessOf,dataAccesses,operandAccess,i354,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc354)
  obtain ⟨fr354,data354,same354⟩ := publish (t:=s358) h354.frame (destSpan he space (off:=64) (n:=8) (by decide) (by decide)).fit
    (destSpan he space (off:=64) (n:=8) (by decide) (by decide)).wr (n:=readLE m (source a idx+57) 8) (GetIndexForNewBuilder.u64At_lt _ _) (by rw [m354,x350])
  have wr354 : Wrote s354.mem.read s358.mem.read (dest a pos+64) 8 (readLE m (source a idx+57) 8) := ⟨data354.2,same354⟩
  have h358 : Ready e a s358 358 := h354.store pc354 l354 df354 r354 fr354 rfl
  rw [b354] at wr354
  have b358 := wr354
  exact ⟨_,
    h358,
    (p350.join p354),
    b358,
    (by rw [r354, r350 .rdi (by decide), grdi]),
    (by rw [r354, r350 .rdx (by decide), grdx]),
    (by rw [r354, r350 .r8 (by decide), gr8]),
    (by rw [r354, r350 .r9 (by decide), gr9]),
    (by rw [r354, r350 .rcx (by decide), grcx]),
    (by rw [r354, r350 .r10 (by decide), gr10])⟩

end Lantern.Proofs.X86_64.GetBuildersSweepWithdrawals

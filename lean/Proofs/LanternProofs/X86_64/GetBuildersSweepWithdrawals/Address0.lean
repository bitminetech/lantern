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

def address0Log (e : Env) (_a : Args) (_idx : Nat) (_pos : Nat) : Log := [
    entry e 342 i342,
    entry e 346 i346]

def address0Data (_e : Env) (a : Args) (idx : Nat) (pos : Nat) : List DataAccess := [
    rd (source a idx+49) 8,
    wr (dest a pos+56) 8]


theorem runAddress0 (ha : admitted e m a) (he : Entry m a)
    {pos : Nat} (space : pos < limit a)
    (hi : idx < a.builders) (read : Lantern.Proofs.GetBuildersSweepWithdrawals.Frame m a s.mem.read)
    (h : Ready e a s 342)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (a.prior))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (idx))
    (grcx : s.regs.get .rcx = addr (source a idx))
    (gr10 : s.regs.get .r10 = addr (dest a pos)) :
    ∃ t, Ready e a t 350 ∧
      Segment e s t (address0Log e a idx pos) (address0Data e a idx pos) ∧
      Lantern.Reference.ForkDataRoot.Wrote s.mem.read t.mem.read (dest a pos+56) 8 (readLE m (source a idx+49) 8) ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rdx = addr (a.prior) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (idx) ∧
      t.regs.get .rcx = addr (source a idx) ∧
      t.regs.get .r10 = addr (dest a pos) := by
  let s342 := s
  have h342 : Ready e a s342 342 := h
  have b342 : s342.mem.read = s.mem.read := rfl
  generalize st342 : step i342 s342 = s346
  obtain ⟨pc342,l342,df342,m342,d342,r342⟩ := exec342 h342.live st342.symm
  have loc342 : s342.regs.get .rcx + 49 = addr (source a idx+49) := by rw [grcx];exact (BitVec.ofNat_add (source a idx) 49).symm
  rw [loc342] at d342
  have p342 := single ha h342 i342 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st342.symm
    (xs:=[rd (source a idx+49) 8]) (by simp [accessOf,dataAccesses,operandAccess,i342,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc342)
  have h346 : Ready e a s346 346 := h342.move pc342 l342 df342 m342 .rax (by simp [sysvCalleeSaved])
    r342 (by rw [r342 _ (by decide)];exact h342.slot)
  have x342 : s346.regs.get .rax = addr (readLE m (source a idx+49) 8) := by exact d342.trans (readWord (s:=s342) (itemSpan he hi (off:=49) (n:=8) (by decide)).fit (show u64At s342.mem.read (source a idx+49) = readLE m (source a idx+49) 8 from by rw [b342];exact read.read he (itemSpan he hi (off:=49) (n:=8) (by decide))))
  have b346 : s346.mem.read = s.mem.read := by rw [m342]
  generalize st346 : step i346 s346 = s350
  obtain ⟨pc346,l346,df346,m346,r346⟩ := exec346 h346.live st346.symm
  have loc346 : s346.regs.get .r10 + 56 = addr (dest a pos+56) := by rw [r342 .r10 (by decide),gr10];exact (BitVec.ofNat_add (dest a pos) 56).symm
  rw [loc346] at m346
  have p346 := single ha h346 i346 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st346.symm
    (xs:=[wr (dest a pos+56) 8]) (by simp [accessOf,dataAccesses,operandAccess,i346,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc346)
  obtain ⟨fr346,data346,same346⟩ := publish (t:=s350) h346.frame (destSpan he space (off:=56) (n:=8) (by decide) (by decide)).fit
    (destSpan he space (off:=56) (n:=8) (by decide) (by decide)).wr (n:=readLE m (source a idx+49) 8) (GetIndexForNewBuilder.u64At_lt _ _) (by rw [m346,x342])
  have wr346 : Wrote s346.mem.read s350.mem.read (dest a pos+56) 8 (readLE m (source a idx+49) 8) := ⟨data346.2,same346⟩
  have h350 : Ready e a s350 350 := h346.store pc346 l346 df346 r346 fr346 rfl
  rw [b346] at wr346
  have b350 := wr346
  exact ⟨_,
    h350,
    (p342.join p346),
    b350,
    (by rw [r346, r342 .rdi (by decide), grdi]),
    (by rw [r346, r342 .rdx (by decide), grdx]),
    (by rw [r346, r342 .r8 (by decide), gr8]),
    (by rw [r346, r342 .r9 (by decide), gr9]),
    (by rw [r346, r342 .rcx (by decide), grcx]),
    (by rw [r346, r342 .r10 (by decide), gr10])⟩

end Lantern.Proofs.X86_64.GetBuildersSweepWithdrawals

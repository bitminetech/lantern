import LanternProofs.PartialSweepAmounts
import LanternProofs.GetPendingPartialWithdrawals
import LanternProofs.X86_64.GetPendingPartialWithdrawals.Flags

namespace Lantern.Proofs.X86_64.GetPendingPartialWithdrawals

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetPendingPartialWithdrawals
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.GetPendingPartialWithdrawals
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
    entry e 400 i400,
    entry e 404 i404]

def address0Data (_e : Env) (a : Args) (idx : Nat) (pos : Nat) : List DataAccess := [
    rd (source a idx+60) 8,
    wr (dest a pos+56) 8]


theorem runAddress0 (ha : admitted e m a) (he : Entry m a)
    {pos : Nat} (space : pos < limit a)
    (hi : idx < a.validators) (read : Lantern.Proofs.GetPendingPartialWithdrawals.Frame m a s.mem.read)
    (h : Ready e a s 400)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (a.prior))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (pending a k))
    (grcx : s.regs.get .rcx = addr (source a idx))
    (gr10 : s.regs.get .r10 = addr (dest a pos)) :
    ∃ t, Ready e a t 408 ∧
      Segment e s t (address0Log e a idx pos) (address0Data e a idx pos) ∧
      Lantern.Reference.ForkDataRoot.Wrote s.mem.read t.mem.read (dest a pos+56) 8 (readLE m (source a idx+60) 8) ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rdx = addr (a.prior) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (pending a k) ∧
      t.regs.get .rcx = addr (source a idx) ∧
      t.regs.get .r10 = addr (dest a pos) := by
  let s400 := s
  have h400 : Ready e a s400 400 := h
  have b400 : s400.mem.read = s.mem.read := rfl
  generalize st400 : step i400 s400 = s404
  obtain ⟨pc400,l400,df400,m400,d400,r400⟩ := exec400 h400.live st400.symm
  have loc400 : s400.regs.get .rcx + 60 = addr (source a idx+60) := by rw [grcx];exact (BitVec.ofNat_add (source a idx) 60).symm
  rw [loc400] at d400
  have p400 := single ha h400 i400 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st400.symm
    (xs:=[rd (source a idx+60) 8]) (by simp [accessOf,dataAccesses,operandAccess,i400,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc400)
  have h404 : Ready e a s404 404 := h400.move pc400 l400 df400 m400 .rax (by simp [sysvCalleeSaved])
    r400 (by rw [r400 _ (by decide)];exact h400.slot)
  have x400 : s404.regs.get .rax = addr (readLE m (source a idx+60) 8) := by exact d400.trans (readWord (s:=s400) (itemSpan he hi (off:=60) (n:=8) (by decide)).fit (show u64At s400.mem.read (source a idx+60) = readLE m (source a idx+60) 8 from by rw [b400];exact read.read he (itemSpan he hi (off:=60) (n:=8) (by decide))))
  have b404 : s404.mem.read = s.mem.read := by rw [m400]
  generalize st404 : step i404 s404 = s408
  obtain ⟨pc404,l404,df404,m404,r404⟩ := exec404 h404.live st404.symm
  have loc404 : s404.regs.get .r10 + 56 = addr (dest a pos+56) := by rw [r400 .r10 (by decide),gr10];exact (BitVec.ofNat_add (dest a pos) 56).symm
  rw [loc404] at m404
  have p404 := single ha h404 i404 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st404.symm
    (xs:=[wr (dest a pos+56) 8]) (by simp [accessOf,dataAccesses,operandAccess,i404,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc404)
  obtain ⟨fr404,data404,same404⟩ := publish (t:=s408) h404.frame (destSpan he space (off:=56) (n:=8) (by decide) (by decide)).fit
    (destSpan he space (off:=56) (n:=8) (by decide) (by decide)).wr (n:=readLE m (source a idx+60) 8) (GetIndexForNewBuilder.u64At_lt _ _) (by rw [m404,x400])
  have wr404 : Wrote s404.mem.read s408.mem.read (dest a pos+56) 8 (readLE m (source a idx+60) 8) := ⟨data404.2,same404⟩
  have h408 : Ready e a s408 408 := h404.store pc404 l404 df404 r404 fr404 rfl
  rw [b404] at wr404
  have b408 := wr404
  exact ⟨_,
    h408,
    (p400.join p404),
    b408,
    (by rw [r404, r400 .rdi (by decide), grdi]),
    (by rw [r404, r400 .rdx (by decide), grdx]),
    (by rw [r404, r400 .r8 (by decide), gr8]),
    (by rw [r404, r400 .r9 (by decide), gr9]),
    (by rw [r404, r400 .rcx (by decide), grcx]),
    (by rw [r404, r400 .r10 (by decide), gr10])⟩

end Lantern.Proofs.X86_64.GetPendingPartialWithdrawals

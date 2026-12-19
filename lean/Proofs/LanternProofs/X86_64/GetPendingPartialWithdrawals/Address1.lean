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

def address1Log (e : Env) (_a : Args) (_idx : Nat) (_pos : Nat) : Log := [
    entry e 408 i408,
    entry e 412 i412]

def address1Data (_e : Env) (a : Args) (idx : Nat) (pos : Nat) : List DataAccess := [
    rd (source a idx+68) 8,
    wr (dest a pos+64) 8]


theorem runAddress1 (ha : admitted e m a) (he : Entry m a)
    {pos : Nat} (space : pos < limit a)
    (hi : idx < a.validators) (read : Lantern.Proofs.GetPendingPartialWithdrawals.Frame m a s.mem.read)
    (h : Ready e a s 408)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (a.prior))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (pending a k))
    (grcx : s.regs.get .rcx = addr (source a idx))
    (gr10 : s.regs.get .r10 = addr (dest a pos)) :
    ∃ t, Ready e a t 416 ∧
      Segment e s t (address1Log e a idx pos) (address1Data e a idx pos) ∧
      Lantern.Reference.ForkDataRoot.Wrote s.mem.read t.mem.read (dest a pos+64) 8 (readLE m (source a idx+68) 8) ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rdx = addr (a.prior) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (pending a k) ∧
      t.regs.get .rcx = addr (source a idx) ∧
      t.regs.get .r10 = addr (dest a pos) := by
  let s408 := s
  have h408 : Ready e a s408 408 := h
  have b408 : s408.mem.read = s.mem.read := rfl
  generalize st408 : step i408 s408 = s412
  obtain ⟨pc408,l408,df408,m408,d408,r408⟩ := exec408 h408.live st408.symm
  have loc408 : s408.regs.get .rcx + 68 = addr (source a idx+68) := by rw [grcx];exact (BitVec.ofNat_add (source a idx) 68).symm
  rw [loc408] at d408
  have p408 := single ha h408 i408 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st408.symm
    (xs:=[rd (source a idx+68) 8]) (by simp [accessOf,dataAccesses,operandAccess,i408,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc408)
  have h412 : Ready e a s412 412 := h408.move pc408 l408 df408 m408 .rax (by simp [sysvCalleeSaved])
    r408 (by rw [r408 _ (by decide)];exact h408.slot)
  have x408 : s412.regs.get .rax = addr (readLE m (source a idx+68) 8) := by exact d408.trans (readWord (s:=s408) (itemSpan he hi (off:=68) (n:=8) (by decide)).fit (show u64At s408.mem.read (source a idx+68) = readLE m (source a idx+68) 8 from by rw [b408];exact read.read he (itemSpan he hi (off:=68) (n:=8) (by decide))))
  have b412 : s412.mem.read = s.mem.read := by rw [m408]
  generalize st412 : step i412 s412 = s416
  obtain ⟨pc412,l412,df412,m412,r412⟩ := exec412 h412.live st412.symm
  have loc412 : s412.regs.get .r10 + 64 = addr (dest a pos+64) := by rw [r408 .r10 (by decide),gr10];exact (BitVec.ofNat_add (dest a pos) 64).symm
  rw [loc412] at m412
  have p412 := single ha h412 i412 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st412.symm
    (xs:=[wr (dest a pos+64) 8]) (by simp [accessOf,dataAccesses,operandAccess,i412,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc412)
  obtain ⟨fr412,data412,same412⟩ := publish (t:=s416) h412.frame (destSpan he space (off:=64) (n:=8) (by decide) (by decide)).fit
    (destSpan he space (off:=64) (n:=8) (by decide) (by decide)).wr (n:=readLE m (source a idx+68) 8) (GetIndexForNewBuilder.u64At_lt _ _) (by rw [m412,x408])
  have wr412 : Wrote s412.mem.read s416.mem.read (dest a pos+64) 8 (readLE m (source a idx+68) 8) := ⟨data412.2,same412⟩
  have h416 : Ready e a s416 416 := h412.store pc412 l412 df412 r412 fr412 rfl
  rw [b412] at wr412
  have b416 := wr412
  exact ⟨_,
    h416,
    (p408.join p412),
    b416,
    (by rw [r412, r408 .rdi (by decide), grdi]),
    (by rw [r412, r408 .rdx (by decide), grdx]),
    (by rw [r412, r408 .r8 (by decide), gr8]),
    (by rw [r412, r408 .r9 (by decide), gr9]),
    (by rw [r412, r408 .rcx (by decide), grcx]),
    (by rw [r412, r408 .r10 (by decide), gr10])⟩

end Lantern.Proofs.X86_64.GetPendingPartialWithdrawals

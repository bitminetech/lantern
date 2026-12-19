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

def address2Log (e : Env) (_a : Args) (_idx : Nat) (_pos : Nat) : Log := [
    entry e 416 i416,
    entry e 419 i419]

def address2Data (_e : Env) (a : Args) (idx : Nat) (pos : Nat) : List DataAccess := [
    rd (source a idx+76) 4,
    wr (dest a pos+72) 8]


theorem runAddress2 (ha : admitted e m a) (he : Entry m a)
    {pos : Nat} (space : pos < limit a)
    (hi : idx < a.validators) (read : Lantern.Proofs.GetPendingPartialWithdrawals.Frame m a s.mem.read)
    (h : Ready e a s 416)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (a.prior))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (pending a k))
    (grcx : s.regs.get .rcx = addr (source a idx))
    (gr10 : s.regs.get .r10 = addr (dest a pos)) :
    ∃ t, Ready e a t 423 ∧
      Segment e s t (address2Log e a idx pos) (address2Data e a idx pos) ∧
      Lantern.Reference.ForkDataRoot.Wrote s.mem.read t.mem.read (dest a pos+72) 8 (readLE m (source a idx+76) 4) ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rdx = addr (a.prior) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (pending a k) := by
  let s416 := s
  have h416 : Ready e a s416 416 := h
  have b416 : s416.mem.read = s.mem.read := rfl
  generalize st416 : step i416 s416 = s419
  obtain ⟨pc416,l416,df416,m416,d416,r416⟩ := exec416 h416.live st416.symm
  have loc416 : s416.regs.get .rcx + 76 = addr (source a idx+76) := by rw [grcx];exact (BitVec.ofNat_add (source a idx) 76).symm
  rw [loc416] at d416
  have p416 := single ha h416 i416 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st416.symm
    (xs:=[rd (source a idx+76) 4]) (by simp [accessOf,dataAccesses,operandAccess,i416,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc416)
  have h419 : Ready e a s419 419 := h416.move pc416 l416 df416 m416 .rax (by simp [sysvCalleeSaved])
    r416 (by rw [r416 _ (by decide)];exact h416.slot)
  have x416 : s419.regs.get .rax = addr (readLE m (source a idx+76) 4) := by exact d416.trans (readPart (s:=s416) (itemSpan he hi (off:=76) (n:=4) (by decide)).fit (show readLE s416.mem.read (source a idx+76) 4 = readLE m (source a idx+76) 4 from by rw [b416];exact read.read he (itemSpan he hi (off:=76) (n:=4) (by decide))))
  have b419 : s419.mem.read = s.mem.read := by rw [m416]
  generalize st419 : step i419 s419 = s423
  obtain ⟨pc419,l419,df419,m419,r419⟩ := exec419 h419.live st419.symm
  have loc419 : s419.regs.get .r10 + 72 = addr (dest a pos+72) := by rw [r416 .r10 (by decide),gr10];exact (BitVec.ofNat_add (dest a pos) 72).symm
  rw [loc419] at m419
  have p419 := single ha h419 i419 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st419.symm
    (xs:=[wr (dest a pos+72) 8]) (by simp [accessOf,dataAccesses,operandAccess,i419,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc419)
  obtain ⟨fr419,data419,same419⟩ := publish (t:=s423) h419.frame (destSpan he space (off:=72) (n:=8) (by decide) (by decide)).fit
    (destSpan he space (off:=72) (n:=8) (by decide) (by decide)).wr (n:=readLE m (source a idx+76) 4) (fourLt _ _) (by rw [m419,x416])
  have wr419 : Wrote s419.mem.read s423.mem.read (dest a pos+72) 8 (readLE m (source a idx+76) 4) := ⟨data419.2,same419⟩
  have h423 : Ready e a s423 423 := h419.store pc419 l419 df419 r419 fr419 rfl
  rw [b419] at wr419
  have b423 := wr419
  exact ⟨_,
    h423,
    (p416.join p419),
    b423,
    (by rw [r419, r416 .rdi (by decide), grdi]),
    (by rw [r419, r416 .rdx (by decide), grdx]),
    (by rw [r419, r416 .r8 (by decide), gr8]),
    (by rw [r419, r416 .r9 (by decide), gr9])⟩

end Lantern.Proofs.X86_64.GetPendingPartialWithdrawals

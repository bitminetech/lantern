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

def bumpLog (e : Env) (_a : Args) : Log := [
    entry e 423 i423,
    entry e 427 i427,
    entry e 431 i431]

def bumpData (_e : Env) (a : Args) : List DataAccess := [
    rd (a.out+32) 8,
    wr (a.out+32) 8]


theorem runBump (ha : admitted e m a) (he : Entry m a)
    {pos : Nat} (space : pos < limit a)
    (count : u64At s.mem.read (a.out+32) = pos)
    (h : Ready e a s 423)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (a.prior))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (pending a k)) :
    ∃ t, Ready e a t 435 ∧
      Segment e s t (bumpLog e a) (bumpData e a) ∧
      Lantern.Reference.ForkDataRoot.Wrote s.mem.read t.mem.read (a.out+32) 8 (pos+1) ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rdx = addr (a.prior) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (pending a k) := by
  let s423 := s
  have h423 : Ready e a s423 423 := h
  have b423 : s423.mem.read = s.mem.read := rfl
  generalize st423 : step i423 s423 = s427
  obtain ⟨pc423,l423,df423,m423,d423,r423⟩ := exec423 h423.live st423.symm
  have loc423 : s423.regs.get .r8 + 32 = addr (a.out+32) := by rw [gr8];exact (BitVec.ofNat_add (a.out) 32).symm
  rw [loc423] at d423
  have p423 := single ha h423 i423 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st423.symm
    (xs:=[rd (a.out+32) 8]) (by simp [accessOf,dataAccesses,operandAccess,i423,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc423)
  have h427 : Ready e a s427 427 := h423.move pc423 l423 df423 m423 .rax (by simp [sysvCalleeSaved])
    r423 (by rw [r423 _ (by decide)];exact h423.slot)
  have x423 : s427.regs.get .rax = addr (pos) := by exact d423.trans (readWord (s:=s423) (outSpan he (off:=32) (by decide) (by decide)).fit (show u64At s423.mem.read (a.out+32) = pos from by rw [b423];exact count))
  have b427 : s427.mem.read = s.mem.read := by rw [m423]
  generalize st427 : step i427 s427 = s431
  obtain ⟨pc427,l427,df427,m427,d427,r427⟩ := exec427 h427.live st427.symm
  have p427 := single ha h427 i427 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st427.symm (xs:=[]) rfl
  have h431 : Ready e a s431 431 := h427.move pc427 l427 df427 m427 .rax (by simp [sysvCalleeSaved])
    r427 (by rw [r427 _ (by decide)];exact h427.slot)
  have x427 : s431.regs.get .rax = addr (pos+1) := by rw [d427,x423];exact (BitVec.ofNat_add pos 1).symm
  have b431 : s431.mem.read = s.mem.read := by rw [m427];exact b427
  generalize st431 : step i431 s431 = s435
  obtain ⟨pc431,l431,df431,m431,r431⟩ := exec431 h431.live st431.symm
  have loc431 : s431.regs.get .r8 + 32 = addr (a.out+32) := by rw [r427 .r8 (by decide),r423 .r8 (by decide),gr8];exact (BitVec.ofNat_add (a.out) 32).symm
  rw [loc431] at m431
  have p431 := single ha h431 i431 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st431.symm
    (xs:=[wr (a.out+32) 8]) (by simp [accessOf,dataAccesses,operandAccess,i431,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc431)
  obtain ⟨fr431,data431,same431⟩ := publish (t:=s435) h431.frame (outSpan he (off:=32) (by decide) (by decide)).fit
    (outSpan he (off:=32) (by decide) (by decide)).wr (n:=pos+1) (by have := params a;omega) (by rw [m431,x427])
  have wr431 : Wrote s431.mem.read s435.mem.read (a.out+32) 8 (pos+1) := ⟨data431.2,same431⟩
  have h435 : Ready e a s435 435 := h431.store pc431 l431 df431 r431 fr431 rfl
  rw [b431] at wr431
  have b435 := wr431
  exact ⟨_,
    h435,
    ((p423.join p427).join p431),
    b435,
    (by rw [r431, r427 .rdi (by decide), r423 .rdi (by decide), grdi]),
    (by rw [r431, r427 .rdx (by decide), r423 .rdx (by decide), grdx]),
    (by rw [r431, r427 .r8 (by decide), r423 .r8 (by decide), gr8]),
    (by rw [r431, r427 .r9 (by decide), r423 .r9 (by decide), gr9])⟩

end Lantern.Proofs.X86_64.GetPendingPartialWithdrawals

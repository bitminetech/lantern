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

def bumpLog (e : Env) (_a : Args) : Log := [
    entry e 437 i437,
    entry e 441 i441,
    entry e 445 i445]

def bumpData (_e : Env) (a : Args) : List DataAccess := [
    rd (a.out+32) 8,
    wr (a.out+32) 8]


theorem runBump (ha : admitted e m a) (he : Entry m a)
    {pos : Nat} (space : pos < limit a)
    (count : u64At s.mem.read (a.out+32) = pos)
    (h : Ready e a s 437)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (a.prior))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (idx)) :
    ∃ t, Ready e a t 449 ∧
      Segment e s t (bumpLog e a) (bumpData e a) ∧
      Lantern.Reference.ForkDataRoot.Wrote s.mem.read t.mem.read (a.out+32) 8 (pos+1) ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rdx = addr (a.prior) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (idx) := by
  let s437 := s
  have h437 : Ready e a s437 437 := h
  have b437 : s437.mem.read = s.mem.read := rfl
  generalize st437 : step i437 s437 = s441
  obtain ⟨pc437,l437,df437,m437,d437,r437⟩ := exec437 h437.live st437.symm
  have loc437 : s437.regs.get .r8 + 32 = addr (a.out+32) := by rw [gr8];exact (BitVec.ofNat_add (a.out) 32).symm
  rw [loc437] at d437
  have p437 := single ha h437 i437 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st437.symm
    (xs:=[rd (a.out+32) 8]) (by simp [accessOf,dataAccesses,operandAccess,i437,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc437)
  have h441 : Ready e a s441 441 := h437.move pc437 l437 df437 m437 .rax (by simp [sysvCalleeSaved])
    r437 (by rw [r437 _ (by decide)];exact h437.slot)
  have x437 : s441.regs.get .rax = addr (pos) := by exact d437.trans (readWord (s:=s437) (outSpan he (off:=32) (by decide) (by decide)).fit (show u64At s437.mem.read (a.out+32) = pos from by rw [b437];exact count))
  have b441 : s441.mem.read = s.mem.read := by rw [m437]
  generalize st441 : step i441 s441 = s445
  obtain ⟨pc441,l441,df441,m441,d441,r441⟩ := exec441 h441.live st441.symm
  have p441 := single ha h441 i441 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st441.symm (xs:=[]) rfl
  have h445 : Ready e a s445 445 := h441.move pc441 l441 df441 m441 .rax (by simp [sysvCalleeSaved])
    r441 (by rw [r441 _ (by decide)];exact h441.slot)
  have x441 : s445.regs.get .rax = addr (pos+1) := by rw [d441,x437];exact (BitVec.ofNat_add pos 1).symm
  have b445 : s445.mem.read = s.mem.read := by rw [m441];exact b441
  generalize st445 : step i445 s445 = s449
  obtain ⟨pc445,l445,df445,m445,r445⟩ := exec445 h445.live st445.symm
  have loc445 : s445.regs.get .r8 + 32 = addr (a.out+32) := by rw [r441 .r8 (by decide),r437 .r8 (by decide),gr8];exact (BitVec.ofNat_add (a.out) 32).symm
  rw [loc445] at m445
  have p445 := single ha h445 i445 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st445.symm
    (xs:=[wr (a.out+32) 8]) (by simp [accessOf,dataAccesses,operandAccess,i445,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc445)
  obtain ⟨fr445,data445,same445⟩ := publish (t:=s449) h445.frame (outSpan he (off:=32) (by decide) (by decide)).fit
    (outSpan he (off:=32) (by decide) (by decide)).wr (n:=pos+1) (by have := params a;omega) (by rw [m445,x441])
  have wr445 : Wrote s445.mem.read s449.mem.read (a.out+32) 8 (pos+1) := ⟨data445.2,same445⟩
  have h449 : Ready e a s449 449 := h445.store pc445 l445 df445 r445 fr445 rfl
  rw [b445] at wr445
  have b449 := wr445
  exact ⟨_,
    h449,
    ((p437.join p441).join p445),
    b449,
    (by rw [r445, r441 .rdi (by decide), r437 .rdi (by decide), grdi]),
    (by rw [r445, r441 .rdx (by decide), r437 .rdx (by decide), grdx]),
    (by rw [r445, r441 .r8 (by decide), r437 .r8 (by decide), gr8]),
    (by rw [r445, r441 .r9 (by decide), r437 .r9 (by decide), gr9])⟩

end Lantern.Proofs.X86_64.GetValidatorsSweepWithdrawals

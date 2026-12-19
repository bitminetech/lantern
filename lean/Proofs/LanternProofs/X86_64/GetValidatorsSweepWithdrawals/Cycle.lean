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

def cycleLog (e : Env) (a : Args) : Log := [
    entry e 449 i449,
    entry e 453 (i453 a.mode),
    entry e 460 i460]

def cycleData (_e : Env) (a : Args) : List DataAccess := [
    rd (field a+8) 8]


theorem runCycle (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem.read ws next k) (small : ws.size ≤ limit a)
    (hi : idx < a.validators)
    (h : Ready e a s 449)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (a.prior))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (idx)) :
    ∃ t, Ready e a t (if idx+1 < a.validators then 465 else 462) ∧
      Segment e s t (cycleLog e a) (cycleData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rdx = addr (a.prior) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (idx+1) := by
  let s449 := s
  have h449 : Ready e a s449 449 := h
  have b449 : s449.mem.read = s.mem.read := rfl
  have hk := pub.done.1
  have read := frame pub small
  generalize st449 : step i449 s449 = s453
  obtain ⟨pc449,l449,df449,m449,d449,r449⟩ := exec449 h449.live st449.symm
  have p449 := single ha h449 i449 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st449.symm (xs:=[]) rfl
  have h453 : Ready e a s453 453 := h449.move pc449 l449 df449 m449 .r9 (by simp [sysvCalleeSaved])
    r449 (by rw [r449 _ (by decide)];exact h449.slot)
  have x449 : s453.regs.get .r9 = addr (idx+1) := by rw [d449,gr9];exact (BitVec.ofNat_add idx 1).symm
  have b453 : s453.mem.read = s.mem.read := by rw [m449]
  generalize st453 : step (i453 a.mode) s453 = s460
  obtain ⟨pc453,l453,df453,m453,cf453,zf453,r453⟩ := exec453 a.mode h453.live st453.symm
  have loc453 : s453.regs.get .rdi + addr (validatorsOffset a.mode.preset + 8) = addr (field a+8) := by rw [r449 .rdi (by decide),grdi];rw [modePreset];unfold field;rw [Nat.add_assoc];exact (BitVec.ofNat_add _ _).symm

  have p453 := single ha h453 (i453 a.mode) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st453.symm
    (xs:=[rd (field a+8) 8]) (by generalize a.mode = pr at loc453 ⊢; cases pr <;> simp [accessOf,dataAccesses,operandAccess,i453,Ea.addr,Ea.offset,rd,wr,Size.bytes,AddBuilderToRegistry.lastField,validatorsOffset,Mode.preset,GetIndexForNewBuilder.slotsPerEpoch,GetIndexForNewBuilder.toEthLibPreset] at loc453 ⊢ <;> exact loc453)
  have load453 := readWord (s:=s453) (fieldSpan he (off:=8) (by decide) (by decide)).fit (show u64At s453.mem.read (field a+8) = a.validators from by rw [b453];exact (read.read he (fieldSpan he (off:=8) (by decide) (by decide)).toInput).trans he.length)
  have h460 : Ready e a s460 460 := h453.store pc453 l453 df453 r453 (by unfold Frame;rw [m453];exact h453.frame) rfl
  have b460 : s460.mem.read = s.mem.read := by rw [m453];exact b453
  obtain ⟨s462,h462,p460,m460,r460⟩ := branch460 ha h460 (idx+1 < a.validators) (by
      simp [Cc.eval,cf453];rw [x449,addrVal (show idx+1 < 2^64 from Nat.lt_of_le_of_lt hi he.validatorsLt),loc453,load453,addrVal he.validatorsLt])
  have b462 : s462.mem.read = s.mem.read := by rw [m460];exact b460
  exact ⟨_,
    h462,
    ((p449.join p453).join p460),
    b462,
    (by rw [r460, r453, r449 .rdi (by decide), grdi]),
    (by rw [r460, r453, r449 .rdx (by decide), grdx]),
    (by rw [r460, r453, r449 .r8 (by decide), gr8]),
    (by rw [r460, r453, x449])⟩

end Lantern.Proofs.X86_64.GetValidatorsSweepWithdrawals

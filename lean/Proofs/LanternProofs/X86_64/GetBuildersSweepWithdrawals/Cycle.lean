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

def cycleLog (e : Env) (a : Args) : Log := [
    entry e 377 i377,
    entry e 381 (i381 a.preset),
    entry e 388 i388]

def cycleData (_e : Env) (a : Args) : List DataAccess := [
    rd (field a+8) 8]


theorem runCycle (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem.read ws next k) (small : ws.size ≤ limit a)
    (hi : idx < a.builders)
    (h : Ready e a s 377)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (a.prior))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (idx)) :
    ∃ t, Ready e a t (if idx+1 < a.builders then 393 else 390) ∧
      Segment e s t (cycleLog e a) (cycleData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rdx = addr (a.prior) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (idx+1) := by
  let s377 := s
  have h377 : Ready e a s377 377 := h
  have b377 : s377.mem.read = s.mem.read := rfl
  have hk := pub.done.1
  have read := frame pub small
  generalize st377 : step i377 s377 = s381
  obtain ⟨pc377,l377,df377,m377,d377,r377⟩ := exec377 h377.live st377.symm
  have p377 := single ha h377 i377 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st377.symm (xs:=[]) rfl
  have h381 : Ready e a s381 381 := h377.move pc377 l377 df377 m377 .r9 (by simp [sysvCalleeSaved])
    r377 (by rw [r377 _ (by decide)];exact h377.slot)
  have x377 : s381.regs.get .r9 = addr (idx+1) := by rw [d377,gr9];exact (BitVec.ofNat_add idx 1).symm
  have b381 : s381.mem.read = s.mem.read := by rw [m377]
  generalize st381 : step (i381 a.preset) s381 = s388
  obtain ⟨pc381,l381,df381,m381,cf381,zf381,r381⟩ := exec381 a.preset h381.live st381.symm
  have loc381 : s381.regs.get .rdi + addr (GetIndexForNewBuilder.buildersOffset a.preset + 8) = addr (field a+8) := by rw [r377 .rdi (by decide),grdi];unfold field;rw [Nat.add_assoc];exact (BitVec.ofNat_add _ _).symm

  have p381 := single ha h381 (i381 a.preset) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st381.symm
    (xs:=[rd (field a+8) 8]) (by generalize a.preset = pr at loc381 ⊢; cases pr <;> simp [accessOf,dataAccesses,operandAccess,i381,Ea.addr,Ea.offset,rd,wr,Size.bytes,AddBuilderToRegistry.lastField,GetIndexForNewBuilder.buildersOffset,GetIndexForNewBuilder.slotsPerEpoch,GetIndexForNewBuilder.toEthLibPreset] at loc381 ⊢ <;> exact loc381)
  have load381 := readWord (s:=s381) (fieldSpan he (off:=8) (by decide) (by decide)).fit (show u64At s381.mem.read (field a+8) = a.builders from by rw [b381];exact (read.read he (fieldSpan he (off:=8) (by decide) (by decide)).toInput).trans he.length)
  have h388 : Ready e a s388 388 := h381.store pc381 l381 df381 r381 (by unfold Frame;rw [m381];exact h381.frame) rfl
  have b388 : s388.mem.read = s.mem.read := by rw [m381];exact b381
  obtain ⟨s390,h390,p388,m388,r388⟩ := branch388 ha h388 (idx+1 < a.builders) (by
      simp [Cc.eval,cf381];rw [x377,addrVal (show idx+1 < 2^64 from Nat.lt_of_le_of_lt hi he.buildersLt),loc381,load381,addrVal he.buildersLt])
  have b390 : s390.mem.read = s.mem.read := by rw [m388];exact b388
  exact ⟨_,
    h390,
    ((p377.join p381).join p388),
    b390,
    (by rw [r388, r381, r377 .rdi (by decide), grdi]),
    (by rw [r388, r381, r377 .rdx (by decide), grdx]),
    (by rw [r388, r381, r377 .r8 (by decide), gr8]),
    (by rw [r388, r381, x377])⟩

end Lantern.Proofs.X86_64.GetBuildersSweepWithdrawals

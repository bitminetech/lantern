import LanternProofs.X86_64.GetValidatorsSweepWithdrawals.ReadFlag
import LanternProofs.ValidatorSweepAmounts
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

def effectivetestLog (e : Env) (_a : Args) (_idx : Nat) : Log := [
    entry e 352 i352,
    entry e 356 i356]

def effectivetestData (_e : Env) (a : Args) (idx : Nat) : List DataAccess := [
    rd (source a idx+80) 8]


theorem runEffectiveTest (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem.read ws next k) (small : ws.size ≤ limit a)
    {amount : UInt64}
    (hi : idx < a.validators)
    (h : Ready e a s 352)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (a.prior))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (idx))
    (gr11 : s.regs.get .r11 = addr ((named idx).toNat))
    (grsi : s.regs.get .rsi = addr (amount.toNat))
    (grcx : s.regs.get .rcx = addr (source a idx))
    (gr10 : s.regs.get .r10 = addr (ceilingAt m a idx)) :
    ∃ t, Ready e a t (if effective m a idx ≠ ceilingAt m a idx then 449 else 358) ∧
      Segment e s t (effectivetestLog e a idx) (effectivetestData e a idx) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rdx = addr (a.prior) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (idx) ∧
      t.regs.get .r11 = addr ((named idx).toNat) ∧
      t.regs.get .rsi = addr (amount.toNat) ∧
      t.regs.get .rcx = addr (source a idx) ∧
      t.regs.get .r10 = addr (ceilingAt m a idx) := by
  let s352 := s
  have h352 : Ready e a s352 352 := h
  have b352 : s352.mem.read = s.mem.read := rfl
  have hk := pub.done.1
  have read := frame pub small
  generalize st352 : step i352 s352 = s356
  obtain ⟨pc352,l352,df352,m352,cf352,zf352,r352⟩ := exec352 h352.live st352.symm
  have loc352 : s352.regs.get .rcx + 80 = addr (source a idx+80) := by rw [grcx];exact (BitVec.ofNat_add (source a idx) 80).symm

  have p352 := single ha h352 i352 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st352.symm
    (xs:=[rd (source a idx+80) 8]) (by simp [accessOf,dataAccesses,operandAccess,i352,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc352)
  have load352 := readWord (s:=s352) (itemAligned he hi (off:=80) (by decide) (by decide)).fit (show u64At s352.mem.read (source a idx+80) = effective m a idx from by rw [b352];exact (read.read he (itemAligned he hi (off:=80) (by decide) (by decide)).toInput).trans rfl)
  have h356 : Ready e a s356 356 := h352.store pc352 l352 df352 r352 (by unfold Frame;rw [m352];exact h352.frame) rfl
  have b356 : s356.mem.read = s.mem.read := by rw [m352]
  obtain ⟨s358,h358,p356,m356,r356⟩ := branch356 ha h356 (effective m a idx ≠ ceilingAt m a idx) (by
      simp only [Cc.eval,zf352];rw [gr10,loc352,load352];exact (notEq (capLt m a idx) (GetIndexForNewBuilder.u64At_lt _ _)).trans ne_comm)
  have b358 : s358.mem.read = s.mem.read := by rw [m356];exact b356
  exact ⟨_,
    h358,
    (p352.join p356),
    b358,
    (by rw [r356, r352, grdi]),
    (by rw [r356, r352, grdx]),
    (by rw [r356, r352, gr8]),
    (by rw [r356, r352, gr9]),
    (by rw [r356, r352, gr11]),
    (by rw [r356, r352, grsi]),
    (by rw [r356, r352, grcx]),
    (by rw [r356, r352, gr10])⟩

end Lantern.Proofs.X86_64.GetValidatorsSweepWithdrawals

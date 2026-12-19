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

def dueLog (e : Env) (a : Args) (_idx : Nat) : Log := [
    entry e 307 i307,
    entry e 311 (i311 a.mode),
    entry e 315 i315,
    entry e 319 i319]

def dueData (_e : Env) (a : Args) (idx : Nat) : List DataAccess := [
    rd (a.state+48) 8,
    rd (source a idx+120) 8]


theorem runDue (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem.read ws next k) (small : ws.size ≤ limit a)
    {amount : UInt64}
    (hi : idx < a.validators)
    (h : Ready e a s 307)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (a.prior))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (idx))
    (gr11 : s.regs.get .r11 = addr ((named idx).toNat))
    (grsi : s.regs.get .rsi = addr (amount.toNat))
    (grcx : s.regs.get .rcx = addr (source a idx)) :
    ∃ t, Ready e a t (if epoch a < due m a idx then 328 else 321) ∧
      Segment e s t (dueLog e a idx) (dueData e a idx) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rdx = addr (a.prior) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (idx) ∧
      t.regs.get .r11 = addr ((named idx).toNat) ∧
      t.regs.get .rsi = addr (amount.toNat) ∧
      t.regs.get .rcx = addr (source a idx) := by
  let s307 := s
  have h307 : Ready e a s307 307 := h
  have b307 : s307.mem.read = s.mem.read := rfl
  have hk := pub.done.1
  have read := frame pub small
  generalize st307 : step i307 s307 = s311
  obtain ⟨pc307,l307,df307,m307,d307,r307⟩ := exec307 h307.live st307.symm
  have loc307 : s307.regs.get .rdi + 48 = addr (a.state+48) := by rw [grdi];exact (BitVec.ofNat_add (a.state) 48).symm
  erw [loc307] at d307
  have p307 := single ha h307 i307 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st307.symm
    (xs:=[rd (a.state+48) 8]) (by simp [accessOf,dataAccesses,operandAccess,i307,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc307)
  have h311 : Ready e a s311 311 := h307.move pc307 l307 df307 m307 .rax (by simp [sysvCalleeSaved])
    r307 (by rw [r307 _ (by decide)];exact h307.slot)
  have x307 : s311.regs.get .rax = addr (a.slot) := by exact d307.trans (readWord (s:=s307) (slotSpan he).fit (show u64At s307.mem.read (a.state+48) = a.slot from by rw [b307];exact (read.read he (slotSpan he).toInput).trans he.clock))
  have b311 : s311.mem.read = s.mem.read := by rw [m307]
  generalize st311 : step (i311 a.mode) s311 = s315
  obtain ⟨pc311,l311,df311,m311,d311,r311⟩ := exec311 a.mode h311.live st311.symm
  have p311 := single ha h311 (i311 a.mode) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st311.symm (xs:=[]) rfl
  have h315 : Ready e a s315 315 := h311.move pc311 l311 df311 m311 .rax (by simp [sysvCalleeSaved])
    r311 (by rw [r311 _ (by decide)];exact h311.slot)
  have x311 : s315.regs.get .rax = addr (epoch a) := by rw [d311,x307,modePreset,clockShift he]
  have b315 : s315.mem.read = s.mem.read := by rw [m311];exact b311
  generalize st315 : step i315 s315 = s319
  obtain ⟨pc315,l315,df315,m315,cf315,zf315,r315⟩ := exec315 h315.live st315.symm
  have loc315 : s315.regs.get .rcx + 120 = addr (source a idx+120) := by rw [r311 .rcx (by decide),r307 .rcx (by decide),grcx];exact (BitVec.ofNat_add (source a idx) 120).symm

  have p315 := single ha h315 i315 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st315.symm
    (xs:=[rd (source a idx+120) 8]) (by simp [accessOf,dataAccesses,operandAccess,i315,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc315)
  have load315 := readWord (s:=s315) (itemAligned he hi (off:=120) (by decide) (by decide)).fit (show u64At s315.mem.read (source a idx+120) = due m a idx from by rw [b315];exact (read.read he (itemAligned he hi (off:=120) (by decide) (by decide)).toInput).trans rfl)
  have h319 : Ready e a s319 319 := h315.store pc315 l315 df315 r315 (by unfold Frame;rw [m315];exact h315.frame) rfl
  have b319 : s319.mem.read = s.mem.read := by rw [m315];exact b315
  obtain ⟨s321,h321,p319,m319,r319⟩ := branch319 ha h319 (epoch a < due m a idx) (by
      simp only [Cc.eval,cf315,decide_eq_true_eq];rw [x311,addrVal (clockLt he),loc315,load315,addrVal (show due m a idx < 2^64 from GetIndexForNewBuilder.u64At_lt _ _)])
  have b321 : s321.mem.read = s.mem.read := by rw [m319];exact b319
  exact ⟨_,
    h321,
    (((p307.join p311).join p315).join p319),
    b321,
    (by rw [r319, r315, r311 .rdi (by decide), r307 .rdi (by decide), grdi]),
    (by rw [r319, r315, r311 .rdx (by decide), r307 .rdx (by decide), grdx]),
    (by rw [r319, r315, r311 .r8 (by decide), r307 .r8 (by decide), gr8]),
    (by rw [r319, r315, r311 .r9 (by decide), r307 .r9 (by decide), gr9]),
    (by rw [r319, r315, r311 .r11 (by decide), r307 .r11 (by decide), gr11]),
    (by rw [r319, r315, r311 .rsi (by decide), r307 .rsi (by decide), grsi]),
    (by rw [r319, r315, r311 .rcx (by decide), r307 .rcx (by decide), grcx])⟩

end Lantern.Proofs.X86_64.GetValidatorsSweepWithdrawals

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

def validLog (e : Env) (a : Args) : Log := [
    entry e 127 (i127 a.preset),
    entry e 134 i134]

def validData (_e : Env) (a : Args) : List DataAccess := [
    rd (field a+8) 8]


theorem runValid (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem.read ws next k) (small : ws.size ≤ limit a)
    (hi : idx < 2^64)
    (h : Ready e a s 127)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (a.prior))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (idx))
    (gr10 : s.regs.get .r10 = addr (a.used)) :
    ∃ t, Ready e a t (if a.builders ≤ idx then 425 else 140) ∧
      Segment e s t (validLog e a) (validData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rdx = addr (a.prior) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (idx) ∧
      t.regs.get .r10 = addr (a.used) := by
  let s127 := s
  have h127 : Ready e a s127 127 := h
  have b127 : s127.mem.read = s.mem.read := rfl
  have hk := pub.done.1
  have read := frame pub small
  generalize st127 : step (i127 a.preset) s127 = s134
  obtain ⟨pc127,l127,df127,m127,cf127,zf127,r127⟩ := exec127 a.preset h127.live st127.symm
  have loc127 : s127.regs.get .rdi + addr (GetIndexForNewBuilder.buildersOffset a.preset + 8) = addr (field a+8) := by rw [grdi];unfold field;rw [Nat.add_assoc];exact (BitVec.ofNat_add _ _).symm

  have p127 := single ha h127 (i127 a.preset) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st127.symm
    (xs:=[rd (field a+8) 8]) (by generalize a.preset = pr at loc127 ⊢; cases pr <;> simp [accessOf,dataAccesses,operandAccess,i127,Ea.addr,Ea.offset,rd,wr,Size.bytes,AddBuilderToRegistry.lastField,GetIndexForNewBuilder.buildersOffset,GetIndexForNewBuilder.slotsPerEpoch,GetIndexForNewBuilder.toEthLibPreset] at loc127 ⊢ <;> exact loc127)
  have load127 := readWord (s:=s127) (fieldSpan he (off:=8) (by decide) (by decide)).fit (show u64At s127.mem.read (field a+8) = a.builders from by rw [b127];exact (read.read he (fieldSpan he (off:=8) (by decide) (by decide)).toInput).trans he.length)
  have h134 : Ready e a s134 134 := h127.store pc127 l127 df127 r127 (by unfold Frame;rw [m127];exact h127.frame) rfl
  have b134 : s134.mem.read = s.mem.read := by rw [m127]
  obtain ⟨s140,h140,p134,m134,r134⟩ := branch134 ha h134 (a.builders ≤ idx) (by
      simp [Cc.eval,cf127];rw [gr9,addrVal hi,loc127,load127,addrVal he.buildersLt])
  have b140 : s140.mem.read = s.mem.read := by rw [m134];exact b134
  exact ⟨_,
    h140,
    (p127.join p134),
    b140,
    (by rw [r134, r127, grdi]),
    (by rw [r134, r127, grdx]),
    (by rw [r134, r127, gr8]),
    (by rw [r134, r127, gr9]),
    (by rw [r134, r127, gr10])⟩

end Lantern.Proofs.X86_64.GetBuildersSweepWithdrawals

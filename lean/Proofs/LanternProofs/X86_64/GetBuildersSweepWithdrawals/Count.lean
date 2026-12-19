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

def countLog (e : Env) (a : Args) : Log := [
    entry e 93 (i93 a.preset),
    entry e 100 i100]

def countData (_e : Env) (a : Args) : List DataAccess := [
    rd (field a+8) 8]


theorem runCount (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem.read ws next k) (small : ws.size ≤ limit a)
    (h : Ready e a s 93)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (a.prior))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (idx))
    (grax : s.regs.get .rax = addr (k)) :
    ∃ t, Ready e a t (if a.builders ≤ k then 410 else 106) ∧
      Segment e s t (countLog e a) (countData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rdx = addr (a.prior) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (idx) := by
  let s93 := s
  have h93 : Ready e a s93 93 := h
  have b93 : s93.mem.read = s.mem.read := rfl
  have hk := pub.done.1
  have read := frame pub small
  generalize st93 : step (i93 a.preset) s93 = s100
  obtain ⟨pc93,l93,df93,m93,cf93,zf93,r93⟩ := exec93 a.preset h93.live st93.symm
  have loc93 : s93.regs.get .rdi + addr (GetIndexForNewBuilder.buildersOffset a.preset + 8) = addr (field a+8) := by rw [grdi];unfold field;rw [Nat.add_assoc];exact (BitVec.ofNat_add _ _).symm

  have p93 := single ha h93 (i93 a.preset) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st93.symm
    (xs:=[rd (field a+8) 8]) (by generalize a.preset = pr at loc93 ⊢; cases pr <;> simp [accessOf,dataAccesses,operandAccess,i93,Ea.addr,Ea.offset,rd,wr,Size.bytes,AddBuilderToRegistry.lastField,GetIndexForNewBuilder.buildersOffset,GetIndexForNewBuilder.slotsPerEpoch,GetIndexForNewBuilder.toEthLibPreset] at loc93 ⊢ <;> exact loc93)
  have load93 := readWord (s:=s93) (fieldSpan he (off:=8) (by decide) (by decide)).fit (show u64At s93.mem.read (field a+8) = a.builders from by rw [b93];exact (read.read he (fieldSpan he (off:=8) (by decide) (by decide)).toInput).trans he.length)
  have h100 : Ready e a s100 100 := h93.store pc93 l93 df93 r93 (by unfold Frame;rw [m93];exact h93.frame) rfl
  have b100 : s100.mem.read = s.mem.read := by rw [m93]
  obtain ⟨s106,h106,p100,m100,r100⟩ := branch100 ha h100 (a.builders ≤ k) (by
      simp [Cc.eval,cf93];rw [grax,addrVal hk,loc93,load93,addrVal he.buildersLt])
  have b106 : s106.mem.read = s.mem.read := by rw [m100];exact b100
  exact ⟨_,
    h106,
    (p93.join p100),
    b106,
    (by rw [r100, r93, grdi]),
    (by rw [r100, r93, grdx]),
    (by rw [r100, r93, gr8]),
    (by rw [r100, r93, gr9])⟩

end Lantern.Proofs.X86_64.GetBuildersSweepWithdrawals

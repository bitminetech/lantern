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

def boundLog (e : Env) (a : Args) : Log := [
    entry e 74 i74,
    entry e 78 (i78 a.mode),
    entry e 84 i84,
    entry e 87 i87]

def boundData (_e : Env) (a : Args) : List DataAccess := [
    rd (a.out+8) 8]


theorem runBound (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem.read ws next k) (small : ws.size ≤ limit a)
    (h : Ready e a s 74)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (a.prior))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (idx)) :
    ∃ t, Ready e a t (if maximum a ≤ k then 482 else 93) ∧
      Segment e s t (boundLog e a) (boundData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rdx = addr (a.prior) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (idx) ∧
      t.regs.get .rax = addr (k) := by
  let s74 := s
  have h74 : Ready e a s74 74 := h
  have b74 : s74.mem.read = s.mem.read := rfl
  have hk := pub.done.1
  have read := frame pub small
  generalize st74 : step i74 s74 = s78
  obtain ⟨pc74,l74,df74,m74,d74,r74⟩ := exec74 h74.live st74.symm
  have loc74 : s74.regs.get .r8 + 8 = addr (a.out+8) := by rw [gr8];exact (BitVec.ofNat_add (a.out) 8).symm
  erw [loc74] at d74
  have p74 := single ha h74 i74 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st74.symm
    (xs:=[rd (a.out+8) 8]) (by simp [accessOf,dataAccesses,operandAccess,i74,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc74)
  have h78 : Ready e a s78 78 := h74.move pc74 l74 df74 m74 .rax (by simp [sysvCalleeSaved])
    r74 (by rw [r74 _ (by decide)];exact h74.slot)
  have x74 : s78.regs.get .rax = addr (k) := by exact d74.trans (readWord (s:=s74) (outSpan he (off:=8) (by decide) (by decide)).fit (show u64At s74.mem.read (a.out+8) = k from by rw [b74];exact pub.done.2))
  have b78 : s78.mem.read = s.mem.read := by rw [m74]
  generalize st78 : step (i78 a.mode) s78 = s84
  obtain ⟨pc78,l78,df78,m78,d78,r78⟩ := exec78 a.mode h78.live st78.symm
  have p78 := single ha h78 (i78 a.mode) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st78.symm (xs:=[]) rfl
  have h84 : Ready e a s84 84 := h78.move pc78 l78 df78 m78 .r10 (by simp [sysvCalleeSaved])
    r78 (by rw [r78 _ (by decide)];exact h78.slot)
  have x78 : s84.regs.get .r10 = addr (maximum a) := by rw [d78,modePreset];unfold maximum;cases a.preset <;> rfl
  have b84 : s84.mem.read = s.mem.read := by rw [m78];exact b78
  generalize st84 : step i84 s84 = s87
  obtain ⟨pc84,l84,df84,m84,cf84,zf84,r84⟩ := exec84 h84.live st84.symm
  have p84 := single ha h84 i84 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st84.symm (xs:=[]) rfl
  have h87 : Ready e a s87 87 := h84.store pc84 l84 df84 r84 (by unfold Frame;rw [m84];exact h84.frame) rfl
  have b87 : s87.mem.read = s.mem.read := by rw [m84];exact b84
  obtain ⟨s93,h93,p87,m87,r87⟩ := branch87 ha h87 (maximum a ≤ k) (by
      simp [Cc.eval,cf84];rw [r78 .rax (by decide),x74,addrVal hk,x78,addrVal (maxLt a)])
  have b93 : s93.mem.read = s.mem.read := by rw [m87];exact b87
  exact ⟨_,
    h93,
    (((p74.join p78).join p84).join p87),
    b93,
    (by rw [r87, r84, r78 .rdi (by decide), r74 .rdi (by decide), grdi]),
    (by rw [r87, r84, r78 .rdx (by decide), r74 .rdx (by decide), grdx]),
    (by rw [r87, r84, r78 .r8 (by decide), r74 .r8 (by decide), gr8]),
    (by rw [r87, r84, r78 .r9 (by decide), r74 .r9 (by decide), gr9]),
    (by rw [r87, r84, r78 .rax (by decide), x74])⟩

end Lantern.Proofs.X86_64.GetValidatorsSweepWithdrawals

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

def prepLog (e : Env) (a : Args) : Log := [
    entry e 67 (i67 a.mode)]

def prepData (_e : Env) (a : Args) : List DataAccess := [
    rd (cursorAddr a) 8]


theorem runPrep (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem.read ws next k) (small : ws.size ≤ limit a)
    (h : Ready e a s 67)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (a.prior))
    (gr8 : s.regs.get .r8 = addr (a.out)) :
    ∃ t, Ready e a t 74 ∧
      Segment e s t (prepLog e a) (prepData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rdx = addr (a.prior) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (a.start) := by
  let s67 := s
  have h67 : Ready e a s67 67 := h
  have b67 : s67.mem.read = s.mem.read := rfl
  have hk := pub.done.1
  have read := frame pub small
  generalize st67 : step (i67 a.mode) s67 = s74
  obtain ⟨pc67,l67,df67,m67,d67,r67⟩ := exec67 a.mode h67.live st67.symm
  have loc67 : s67.regs.get .rdi + addr (match a.mode with | .legacy => 2736752 | .modern => 2736752 | .gloas => 2736768 | .legacyMin => 10352 | .modernMin => 10352 | .gloasMin => 10368) = addr (cursorAddr a) := by rw [grdi];unfold cursorAddr Args.mode;rw [← BitVec.ofNat_add];cases a.preset <;> cases a.era <;> rfl
  erw [loc67] at d67
  have p67 := single ha h67 (i67 a.mode) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st67.symm
    (xs:=[rd (cursorAddr a) 8]) (by generalize a.mode = pr at loc67 ⊢; cases pr <;> simp [accessOf,dataAccesses,operandAccess,i67,Ea.addr,Ea.offset,rd,wr,Size.bytes,AddBuilderToRegistry.lastField,validatorsOffset,Mode.preset,GetIndexForNewBuilder.slotsPerEpoch,GetIndexForNewBuilder.toEthLibPreset] at loc67 ⊢ <;> exact loc67)
  have h74 : Ready e a s74 74 := h67.move pc67 l67 df67 m67 .r9 (by simp [sysvCalleeSaved])
    r67 (by rw [r67 _ (by decide)];exact h67.slot)
  have x67 : s74.regs.get .r9 = addr (a.start) := by exact d67.trans (readWord (s:=s67) (cursorSpan he).fit (show u64At s67.mem.read (cursorAddr a) = a.start from by rw [b67];exact (read.read he (cursorSpan he).toInput).trans he.cursor))
  have b74 : s74.mem.read = s.mem.read := by rw [m67]
  exact ⟨_,
    h74,
    p67,
    b74,
    (by rw [r67 .rdi (by decide), grdi]),
    (by rw [r67 .rdx (by decide), grdx]),
    (by rw [r67 .r8 (by decide), gr8]),
    x67⟩

end Lantern.Proofs.X86_64.GetValidatorsSweepWithdrawals

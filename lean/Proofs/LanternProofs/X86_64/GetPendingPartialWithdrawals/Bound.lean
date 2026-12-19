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

def boundLog (e : Env) (a : Args) : Log := [
    entry e 77 i77,
    entry e 81 (i81 a.mode),
    entry e 88 i88]

def boundData (_e : Env) (a : Args) : List DataAccess := [
    rd (a.out+8) 8,
    rd (cursorAddr a+8) 8]


theorem runBound (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem.read ws next k) (small : ws.size ≤ limit a)
    (h : Ready e a s 77)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (a.prior))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (pending a k)) :
    ∃ t, Ready e a t (if a.queued ≤ k then 456 else 94) ∧
      Segment e s t (boundLog e a) (boundData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rdx = addr (a.prior) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (pending a k) := by
  let s77 := s
  have h77 : Ready e a s77 77 := h
  have b77 : s77.mem.read = s.mem.read := rfl
  have hk := pub.done.1
  have read := frame pub small
  generalize st77 : step i77 s77 = s81
  obtain ⟨pc77,l77,df77,m77,d77,r77⟩ := exec77 h77.live st77.symm
  have loc77 : s77.regs.get .r8 + 8 = addr (a.out+8) := by rw [gr8];exact (BitVec.ofNat_add (a.out) 8).symm
  erw [loc77] at d77
  have p77 := single ha h77 i77 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st77.symm
    (xs:=[rd (a.out+8) 8]) (by simp [accessOf,dataAccesses,operandAccess,i77,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc77)
  have h81 : Ready e a s81 81 := h77.move pc77 l77 df77 m77 .rax (by simp [sysvCalleeSaved])
    r77 (by rw [r77 _ (by decide)];exact h77.slot)
  have x77 : s81.regs.get .rax = addr (k) := by exact d77.trans (readWord (s:=s77) (outSpan he (off:=8) (by decide) (by decide)).fit (show u64At s77.mem.read (a.out+8) = k from by rw [b77];exact pub.done.2))
  have b81 : s81.mem.read = s.mem.read := by rw [m77]
  generalize st81 : step (i81 a.mode) s81 = s88
  obtain ⟨pc81,l81,df81,m81,cf81,zf81,r81⟩ := exec81 a.mode h81.live st81.symm
  have loc81 : s81.regs.get .rdi + addr (match a.mode with | .modern => 2736848 | .gloas => 2736864 | .modernMin => 10448 | .gloasMin => 10464) = addr (cursorAddr a+8) := by rw [r77 .rdi (by decide),grdi];unfold cursorAddr Args.mode;rw [← BitVec.ofNat_add];cases a.preset <;> cases a.era <;> rfl

  have p81 := single ha h81 (i81 a.mode) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st81.symm
    (xs:=[rd (cursorAddr a+8) 8]) (by generalize a.mode = pr at loc81 ⊢; cases pr <;> simp [accessOf,dataAccesses,operandAccess,i81,Ea.addr,Ea.offset,rd,wr,Size.bytes,AddBuilderToRegistry.lastField,validatorsOffset,Mode.preset,GetIndexForNewBuilder.slotsPerEpoch,GetIndexForNewBuilder.toEthLibPreset] at loc81 ⊢ <;> exact loc81)
  have load81 := readWord (s:=s81) (cursorSpan he (off:=8) (by decide) (by decide)).fit (show u64At s81.mem.read (cursorAddr a+8) = a.queued from by rw [b81];exact (read.read he (cursorSpan he (off:=8) (by decide) (by decide)).toInput).trans he.count)
  have h88 : Ready e a s88 88 := h81.store pc81 l81 df81 r81 (by unfold Frame;rw [m81];exact h81.frame) rfl
  have b88 : s88.mem.read = s.mem.read := by rw [m81];exact b81
  obtain ⟨s94,h94,p88,m88,r88⟩ := branch88 ha h88 (a.queued ≤ k) (by
      simp only [Cc.eval,cf81,Bool.not_eq_true,decide_eq_false_iff_not,decide_eq_true_eq,Nat.not_lt];erw [x77,addrVal hk,loc81,load81,addrVal he.queuedLt];simp)
  have b94 : s94.mem.read = s.mem.read := by rw [m88];exact b88
  exact ⟨_,
    h94,
    ((p77.join p81).join p88),
    b94,
    (by rw [r88, r81, r77 .rdi (by decide), grdi]),
    (by rw [r88, r81, r77 .rdx (by decide), grdx]),
    (by rw [r88, r81, r77 .r8 (by decide), gr8]),
    (by rw [r88, r81, r77 .r9 (by decide), gr9])⟩

end Lantern.Proofs.X86_64.GetPendingPartialWithdrawals

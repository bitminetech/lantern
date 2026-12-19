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

def validLog (e : Env) (a : Args) (_k : Nat) : Log := [
    entry e 143 i143,
    entry e 146 (i146 a.mode),
    entry e 153 i153]

def validData (_e : Env) (a : Args) (k : Nat) : List DataAccess := [
    rd (pending a k) 8,
    rd (field a+8) 8]


theorem runValid (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem.read ws next k) (small : ws.size ≤ limit a)
    (hq : k < a.queued)
    (h : Ready e a s 143)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (a.prior))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (pending a k))
    (gr10 : s.regs.get .r10 = addr (a.used)) :
    ∃ t, Ready e a t (if a.validators ≤ target m a k then 471 else 159) ∧
      Segment e s t (validLog e a k) (validData e a k) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rdx = addr (a.prior) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (pending a k) ∧
      t.regs.get .r10 = addr (a.used) ∧
      t.regs.get .r11 = addr (target m a k) := by
  let s143 := s
  have h143 : Ready e a s143 143 := h
  have b143 : s143.mem.read = s.mem.read := rfl
  have hk := pub.done.1
  have read := frame pub small
  generalize st143 : step i143 s143 = s146
  obtain ⟨pc143,l143,df143,m143,d143,r143⟩ := exec143 h143.live st143.symm
  have loc143 : s143.regs.get .r9 = addr (pending a k) := by rw [gr9]
  erw [loc143] at d143
  have p143 := single ha h143 i143 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st143.symm
    (xs:=[rd (pending a k) 8]) (by simp [accessOf,dataAccesses,operandAccess,i143,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc143)
  have h146 : Ready e a s146 146 := h143.move pc143 l143 df143 m143 .r11 (by simp [sysvCalleeSaved])
    r143 (by rw [r143 _ (by decide)];exact h143.slot)
  have x143 : s146.regs.get .r11 = addr (target m a k) := by exact d143.trans (readWord (s:=s143) (pendingSpan he hq (off:=0) (by decide) (by decide)).fit (show u64At s143.mem.read (pending a k) = target m a k from by rw [b143];exact (read.read he (pendingSpan he hq (off:=0) (by decide) (by decide)).toInput).trans rfl))
  have b146 : s146.mem.read = s.mem.read := by rw [m143]
  generalize st146 : step (i146 a.mode) s146 = s153
  obtain ⟨pc146,l146,df146,m146,cf146,zf146,r146⟩ := exec146 a.mode h146.live st146.symm
  have loc146 : s146.regs.get .rdi + addr (validatorsOffset a.mode.preset + 8) = addr (field a+8) := by rw [r143 .rdi (by decide),grdi];rw [modePreset];unfold field;rw [Nat.add_assoc];exact (BitVec.ofNat_add _ _).symm

  have p146 := single ha h146 (i146 a.mode) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st146.symm
    (xs:=[rd (field a+8) 8]) (by generalize a.mode = pr at loc146 ⊢; cases pr <;> simp [accessOf,dataAccesses,operandAccess,i146,Ea.addr,Ea.offset,rd,wr,Size.bytes,AddBuilderToRegistry.lastField,validatorsOffset,Mode.preset,GetIndexForNewBuilder.slotsPerEpoch,GetIndexForNewBuilder.toEthLibPreset] at loc146 ⊢ <;> exact loc146)
  have load146 := readWord (s:=s146) (fieldSpan he (off:=8) (by decide) (by decide)).fit (show u64At s146.mem.read (field a+8) = a.validators from by rw [b146];exact (read.read he (fieldSpan he (off:=8) (by decide) (by decide)).toInput).trans he.length)
  have h153 : Ready e a s153 153 := h146.store pc146 l146 df146 r146 (by unfold Frame;rw [m146];exact h146.frame) rfl
  have b153 : s153.mem.read = s.mem.read := by rw [m146];exact b146
  obtain ⟨s159,h159,p153,m153,r153⟩ := branch153 ha h153 (a.validators ≤ target m a k) (by
      simp [Cc.eval,cf146];rw [x143,addrVal (show target m a k < 2^64 from GetIndexForNewBuilder.u64At_lt _ _),loc146,load146,addrVal he.validatorsLt])
  have b159 : s159.mem.read = s.mem.read := by rw [m153];exact b153
  exact ⟨_,
    h159,
    ((p143.join p146).join p153),
    b159,
    (by rw [r153, r146, r143 .rdi (by decide), grdi]),
    (by rw [r153, r146, r143 .rdx (by decide), grdx]),
    (by rw [r153, r146, r143 .r8 (by decide), gr8]),
    (by rw [r153, r146, r143 .r9 (by decide), gr9]),
    (by rw [r153, r146, r143 .r10 (by decide), gr10]),
    (by rw [r153, r146, x143])⟩

end Lantern.Proofs.X86_64.GetPendingPartialWithdrawals

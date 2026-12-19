import LanternProofs.ParticipationMatching
import LanternProofs.GetUnslashedParticipatingIndices
import LanternProofs.X86_64.GetUnslashedParticipatingIndices.Branches

namespace Lantern.Proofs.X86_64.GetUnslashedParticipatingIndices

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetUnslashedParticipatingIndices
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.GetUnslashedParticipatingIndices
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {j : Nat}

def curLog (e : Env) (a : Args) : Log := [
    entry e 92 (i92 a.preset)]

def curData (_e : Env) (a : Args) : List DataAccess := [
    rd (flagsField a+16) 8]


theorem runCur (ha : admitted e m a) (he : Entry m a)
    (read : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s.mem.read)
    (h : Ready e a s 92)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (a.epoch))
    (grcx : s.regs.get .rcx = addr (a.bit))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (a.validators)) :
    ∃ t, Ready e a t 99 ∧
      Segment e s t (curLog e a) (curData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rdx = addr (a.epoch) ∧
      t.regs.get .rcx = addr (a.bit) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (a.validators) ∧
      t.regs.get .rsi = addr (a.cur) := by
  let s92 := s
  have h92 : Ready e a s92 92 := h
  have b92 : s92.mem.read = s.mem.read := rfl
  generalize st92 : step (i92 a.preset) s92 = s99
  obtain ⟨pc92,l92,df92,m92,d92,r92⟩ := exec92 a.preset h92.live st92.symm
  have loc92 : s92.regs.get .rdi + addr (flagsOffset a.preset + 16) = addr (flagsField a+16) := by rw [grdi];unfold flagsField;rw [Nat.add_assoc];exact (BitVec.ofNat_add _ _).symm
  erw [loc92] at d92
  have p92 := single ha h92 (i92 a.preset) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st92.symm
    (xs:=[rd (flagsField a+16) 8]) (by generalize a.preset = pr at loc92 ⊢; cases pr <;> simp [accessOf,dataAccesses,operandAccess,i92,Ea.addr,Ea.offset,rd,wr,Size.bytes,flagsOffset,validatorsOffset,GetIndexForNewBuilder.slotsPerEpoch,GetIndexForNewBuilder.toEthLibPreset] at loc92 ⊢ <;> exact loc92)
  have h99 : Ready e a s99 99 := h92.move pc92 l92 df92 m92 .rsi (by simp [sysvCalleeSaved])
    r92 (by rw [r92 _ (by decide)];exact h92.slot)
  have x92 : s99.regs.get .rsi = addr (a.cur) := by exact d92.trans (readWord (s:=s92) (flagsSpan he (off:=16) (by decide) (by decide)).fit (show u64At s92.mem.read (flagsField a+16) = a.cur from by rw [b92];exact (read.read he (flagsSpan he (off:=16) (by decide) (by decide)).toInput).trans he.curRef))
  have b99 : s99.mem.read = s.mem.read := by rw [m92]
  exact ⟨_,
    h99,
    p92,
    b99,
    (by rw [r92 .rdi (by decide), grdi]),
    (by rw [r92 .rdx (by decide), grdx]),
    (by rw [r92 .rcx (by decide), grcx]),
    (by rw [r92 .r8 (by decide), gr8]),
    (by rw [r92 .r9 (by decide), gr9]),
    x92⟩

end Lantern.Proofs.X86_64.GetUnslashedParticipatingIndices

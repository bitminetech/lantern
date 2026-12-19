import LanternProofs.InactivityArithmetic
import LanternProofs.InactivityFold
import LanternProofs.X86_64.ProcessInactivityUpdates.Branches

namespace Lantern.Proofs.X86_64.ProcessInactivityUpdates

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.ProcessInactivityUpdates
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.ProcessInactivityUpdates
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
open EthLib.Consensus (hasFlag)
def hitLog (e : Env) (_a : Args) (_idx : Nat) : Log := [
    entry e 168 i168,
    entry e 171 i171,
    entry e 174 i174]

def hitData (_e : Env) (a : Args) (idx : Nat) : List DataAccess := [
    rd (dest a idx) 8]


theorem runHit (ha : admitted e m a) (he : Entry m a)
    (read : Progress m a s.mem.read idx)
    (hi : idx < a.validators)
    (h : Ready e a s 168)
    (grdi : s.regs.get .rdi = addr (source a idx))
    (grsi : s.regs.get .rsi = addr (biasPtr a))
    (grdx : s.regs.get .rdx = addr (recovery a))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr8 : s.regs.get .r8 = addr (current a))
    (gr9 : s.regs.get .r9 = addr (atFlag a idx))
    (gr10 : s.regs.get .r10 = addr (dest a idx))
    (gr11 : s.regs.get .r11 = addr (a.validators - idx)) :
    ∃ t, Ready e a t (if (a.scores idx).toNat = 0 then 215 else 176) ∧
      Segment e s t (hitLog e a idx) (hitData e a idx) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (source a idx) ∧
      t.regs.get .rsi = addr (biasPtr a) ∧
      t.regs.get .rdx = addr (recovery a) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .r8 = addr (current a) ∧
      t.regs.get .r9 = addr (atFlag a idx) ∧
      t.regs.get .r10 = addr (dest a idx) ∧
      t.regs.get .r11 = addr (a.validators - idx) ∧
      t.regs.get .rax = addr ((a.scores idx).toNat) := by
  let s168 := s
  have h168 : Ready e a s168 168 := h
  have b168 : s168.mem.read = s.mem.read := rfl
  generalize st168 : step i168 s168 = s171
  obtain ⟨pc168,l168,df168,m168,d168,r168⟩ := exec168 h168.live st168.symm
  have loc168 : s168.regs.get .r10 = addr (dest a idx) := by rw [gr10]
  erw [loc168] at d168
  have p168 := single ha h168 i168 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st168.symm
    (xs:=[rd (dest a idx) 8]) (by simp [accessOf,dataAccesses,operandAccess,i168,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc168)
  have h171 : Ready e a s171 171 := h168.move pc168 l168 df168 m168 .rax (by simp [sysvCalleeSaved])
    r168 (by rw [r168 _ (by decide)];exact h168.slot)
  have x168 : s171.regs.get .rax = addr ((a.scores idx).toNat) := by exact d168.trans (readWord (s:=s168) (destSpan he hi).fit (show u64At s168.mem.read (dest a idx) = (a.scores idx).toNat from by rw [b168];exact read.score hi))
  have b171 : s171.mem.read = s.mem.read := by rw [m168]
  generalize st171 : step i171 s171 = s174
  obtain ⟨pc171,l171,df171,m171,zf171,r171⟩ := exec171 h171.live st171.symm
  have p171 := single ha h171 i171 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st171.symm (xs:=[]) rfl
  have h174 : Ready e a s174 174 := h171.store pc171 l171 df171 r171 (by unfold Frame;rw [m171];exact h171.frame) rfl
  have b174 : s174.mem.read = s.mem.read := by rw [m171];exact b171
  obtain ⟨s176,h176,p174,m174,r174⟩ := branch174 ha h174 ((a.scores idx).toNat = 0) (by
      simp only [Cc.eval,zf171];rw [x168];rw [beq_iff_eq];exact addrZero (a.scores idx).toNat_lt)
  have b176 : s176.mem.read = s.mem.read := by rw [m174];exact b174
  exact ⟨_,
    h176,
    ((p168.join p171).join p174),
    b176,
    (by rw [r174, r171, r168 .rdi (by decide), grdi]),
    (by rw [r174, r171, r168 .rsi (by decide), grsi]),
    (by rw [r174, r171, r168 .rdx (by decide), grdx]),
    (by rw [r174, r171, r168 .rcx (by decide), grcx]),
    (by rw [r174, r171, r168 .r8 (by decide), gr8]),
    (by rw [r174, r171, r168 .r9 (by decide), gr9]),
    (by rw [r174, r171, r168 .r10 (by decide), gr10]),
    (by rw [r174, r171, r168 .r11 (by decide), gr11]),
    (by rw [r174, r171, x168])⟩

end Lantern.Proofs.X86_64.ProcessInactivityUpdates

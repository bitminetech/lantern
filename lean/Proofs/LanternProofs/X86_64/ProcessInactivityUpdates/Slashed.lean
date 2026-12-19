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
def slashedLog (e : Env) (_a : Args) (_idx : Nat) : Log := [
    entry e 147 i147,
    entry e 151 i151,
    entry e 154 i154]

def slashedData (_e : Env) (a : Args) (idx : Nat) : List DataAccess := [
    rd (source a idx+88) 1]


theorem runSlashed (ha : admitted e m a) (he : Entry m a)
    (read : Progress m a s.mem.read idx)
    (hi : idx < a.validators)
    (h : Ready e a s 147)
    (grdi : s.regs.get .rdi = addr (source a idx))
    (grsi : s.regs.get .rsi = addr (biasPtr a))
    (grdx : s.regs.get .rdx = addr (recovery a))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr8 : s.regs.get .r8 = addr (current a))
    (gr9 : s.regs.get .r9 = addr (atFlag a idx))
    (gr10 : s.regs.get .r10 = addr (dest a idx))
    (gr11 : s.regs.get .r11 = addr (a.validators - idx)) :
    ∃ t, Ready e a t (if slashed a idx = true then 200 else 156) ∧
      Segment e s t (slashedLog e a idx) (slashedData e a idx) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (source a idx) ∧
      t.regs.get .rsi = addr (biasPtr a) ∧
      t.regs.get .rdx = addr (recovery a) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .r8 = addr (current a) ∧
      t.regs.get .r9 = addr (atFlag a idx) ∧
      t.regs.get .r10 = addr (dest a idx) ∧
      t.regs.get .r11 = addr (a.validators - idx) := by
  let s147 := s
  have h147 : Ready e a s147 147 := h
  have b147 : s147.mem.read = s.mem.read := rfl
  generalize st147 : step i147 s147 = s151
  obtain ⟨pc147,l147,df147,m147,d147,r147⟩ := exec147 h147.live st147.symm
  have loc147 : s147.regs.get .rdi + 88 = addr (source a idx+88) := by rw [grdi];exact (BitVec.ofNat_add (source a idx) 88).symm
  erw [loc147] at d147
  have p147 := single ha h147 i147 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st147.symm
    (xs:=[rd (source a idx+88) 1]) (by simp [accessOf,dataAccesses,operandAccess,i147,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc147)
  have h151 : Ready e a s151 151 := h147.move pc147 l147 df147 m147 .rax (by simp [sysvCalleeSaved])
    r147 (by rw [r147 _ (by decide)];exact h147.slot)
  have x147 : s151.regs.get .rax = addr (u8At m (source a idx+88)) := by exact d147.trans (readFlag (s:=s147) (itemSpan he hi (off:=88) (n:=1) (by decide)).fit (show readLE s147.mem.read (source a idx+88) 1 = u8At m (source a idx+88) from by rw [b147];exact (read.read (Nat.le_of_lt hi) (itemSpan he hi (off:=88) (n:=1) (by decide))).trans (byteEq _ _)))
  have b151 : s151.mem.read = s.mem.read := by rw [m147]
  generalize st151 : step i151 s151 = s154
  obtain ⟨pc151,l151,df151,m151,zf151,r151⟩ := exec151 h151.live st151.symm
  have p151 := single ha h151 i151 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st151.symm (xs:=[]) rfl
  have h154 : Ready e a s154 154 := h151.store pc151 l151 df151 r151 (by unfold Frame;rw [m151];exact h151.frame) rfl
  have b154 : s154.mem.read = s.mem.read := by rw [m151];exact b151
  obtain ⟨s156,h156,p154,m154,r154⟩ := branch154 ha h154 (slashed a idx = true) (by
      simp only [Cc.eval,zf151];rw [x147];rw [Bool.not_eq_true',beq_eq_false_iff_ne];exact rowNonzero he hi)
  have b156 : s156.mem.read = s.mem.read := by rw [m154];exact b154
  exact ⟨_,
    h156,
    ((p147.join p151).join p154),
    b156,
    (by rw [r154, r151, r147 .rdi (by decide), grdi]),
    (by rw [r154, r151, r147 .rsi (by decide), grsi]),
    (by rw [r154, r151, r147 .rdx (by decide), grdx]),
    (by rw [r154, r151, r147 .rcx (by decide), grcx]),
    (by rw [r154, r151, r147 .r8 (by decide), gr8]),
    (by rw [r154, r151, r147 .r9 (by decide), gr9]),
    (by rw [r154, r151, r147 .r10 (by decide), gr10]),
    (by rw [r154, r151, r147 .r11 (by decide), gr11])⟩

end Lantern.Proofs.X86_64.ProcessInactivityUpdates

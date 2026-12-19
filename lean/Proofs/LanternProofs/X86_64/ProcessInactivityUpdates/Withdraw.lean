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
def withdrawLog (e : Env) (_a : Args) (_idx : Nat) : Log := [
    entry e 191 i191,
    entry e 195 i195,
    entry e 198 i198]

def withdrawData (_e : Env) (a : Args) (idx : Nat) : List DataAccess := [
    rd (source a idx+120) 8]


theorem runWithdraw (ha : admitted e m a) (he : Entry m a)
    (read : Progress m a s.mem.read idx)
    (hi : idx < a.validators)
    (h : Ready e a s 191)
    (grdi : s.regs.get .rdi = addr (source a idx))
    (grsi : s.regs.get .rsi = addr (biasPtr a))
    (grdx : s.regs.get .rdx = addr (recovery a))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr8 : s.regs.get .r8 = addr (current a))
    (gr9 : s.regs.get .r9 = addr (atFlag a idx))
    (gr10 : s.regs.get .r10 = addr (dest a idx))
    (gr11 : s.regs.get .r11 = addr (a.validators - idx)) :
    ∃ t, Ready e a t (if withdraw a idx ≤ current a then 235 else 200) ∧
      Segment e s t (withdrawLog e a idx) (withdrawData e a idx) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (source a idx) ∧
      t.regs.get .rsi = addr (biasPtr a) ∧
      t.regs.get .rdx = addr (recovery a) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .r8 = addr (current a) ∧
      t.regs.get .r9 = addr (atFlag a idx) ∧
      t.regs.get .r10 = addr (dest a idx) ∧
      t.regs.get .r11 = addr (a.validators - idx) := by
  let s191 := s
  have h191 : Ready e a s191 191 := h
  have b191 : s191.mem.read = s.mem.read := rfl
  generalize st191 : step i191 s191 = s195
  obtain ⟨pc191,l191,df191,m191,d191,r191⟩ := exec191 h191.live st191.symm
  have loc191 : s191.regs.get .rdi + 120 = addr (source a idx+120) := by rw [grdi];exact (BitVec.ofNat_add (source a idx) 120).symm
  erw [loc191] at d191
  have p191 := single ha h191 i191 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st191.symm
    (xs:=[rd (source a idx+120) 8]) (by simp [accessOf,dataAccesses,operandAccess,i191,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc191)
  have h195 : Ready e a s195 195 := h191.move pc191 l191 df191 m191 .rax (by simp [sysvCalleeSaved])
    r191 (by rw [r191 _ (by decide)];exact h191.slot)
  have x191 : s195.regs.get .rax = addr (withdraw a idx) := by exact d191.trans (readWord (s:=s191) (itemAligned he hi (off:=120) (by decide) (by decide)).fit (show u64At s191.mem.read (source a idx+120) = withdraw a idx from by rw [b191];exact (read.read (Nat.le_of_lt hi) (itemAligned he hi (off:=120) (by decide) (by decide)).toInput).trans (rowValues he hi).2.2.1))
  have b195 : s195.mem.read = s.mem.read := by rw [m191]
  generalize st195 : step i195 s195 = s198
  obtain ⟨pc195,l195,df195,m195,cf195,zf195,r195⟩ := exec195 h195.live st195.symm
  have p195 := single ha h195 i195 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st195.symm (xs:=[]) rfl
  have h198 : Ready e a s198 198 := h195.store pc195 l195 df195 r195 (by unfold Frame;rw [m195];exact h195.frame) rfl
  have b198 : s198.mem.read = s.mem.read := by rw [m195];exact b195
  obtain ⟨s200,h200,p198,m198,r198⟩ := branch198 ha h198 (withdraw a idx ≤ current a) (by
      simp [Cc.eval,cf195];rw [r191 .r8 (by decide),gr8,x191,addrVal (currentLt a),addrVal (show withdraw a idx < 2^64 by rw [← (rowValues he hi).2.2.1];exact GetIndexForNewBuilder.u64At_lt _ _)])
  have b200 : s200.mem.read = s.mem.read := by rw [m198];exact b198
  exact ⟨_,
    h200,
    ((p191.join p195).join p198),
    b200,
    (by rw [r198, r195, r191 .rdi (by decide), grdi]),
    (by rw [r198, r195, r191 .rsi (by decide), grsi]),
    (by rw [r198, r195, r191 .rdx (by decide), grdx]),
    (by rw [r198, r195, r191 .rcx (by decide), grcx]),
    (by rw [r198, r195, r191 .r8 (by decide), gr8]),
    (by rw [r198, r195, r191 .r9 (by decide), gr9]),
    (by rw [r198, r195, r191 .r10 (by decide), gr10]),
    (by rw [r198, r195, r191 .r11 (by decide), gr11])⟩

end Lantern.Proofs.X86_64.ProcessInactivityUpdates

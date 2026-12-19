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
def activationLog (e : Env) (_a : Args) (_idx : Nat) : Log := [
    entry e 129 i129,
    entry e 133 i133,
    entry e 136 i136]

def activationData (_e : Env) (a : Args) (idx : Nat) : List DataAccess := [
    rd (source a idx+104) 8]


theorem runActivation (ha : admitted e m a) (he : Entry m a)
    (read : Progress m a s.mem.read idx)
    (hi : idx < a.validators)
    (h : Ready e a s 129)
    (grdi : s.regs.get .rdi = addr (source a idx))
    (grsi : s.regs.get .rsi = addr (biasPtr a))
    (grdx : s.regs.get .rdx = addr (recovery a))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr8 : s.regs.get .r8 = addr (current a))
    (gr9 : s.regs.get .r9 = addr (atFlag a idx))
    (gr10 : s.regs.get .r10 = addr (dest a idx))
    (gr11 : s.regs.get .r11 = addr (a.validators - idx)) :
    ∃ t, Ready e a t (if current a ≤ activation a idx then 182 else 138) ∧
      Segment e s t (activationLog e a idx) (activationData e a idx) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (source a idx) ∧
      t.regs.get .rsi = addr (biasPtr a) ∧
      t.regs.get .rdx = addr (recovery a) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .r8 = addr (current a) ∧
      t.regs.get .r9 = addr (atFlag a idx) ∧
      t.regs.get .r10 = addr (dest a idx) ∧
      t.regs.get .r11 = addr (a.validators - idx) := by
  let s129 := s
  have h129 : Ready e a s129 129 := h
  have b129 : s129.mem.read = s.mem.read := rfl
  generalize st129 : step i129 s129 = s133
  obtain ⟨pc129,l129,df129,m129,d129,r129⟩ := exec129 h129.live st129.symm
  have loc129 : s129.regs.get .rdi + 104 = addr (source a idx+104) := by rw [grdi];exact (BitVec.ofNat_add (source a idx) 104).symm
  erw [loc129] at d129
  have p129 := single ha h129 i129 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st129.symm
    (xs:=[rd (source a idx+104) 8]) (by simp [accessOf,dataAccesses,operandAccess,i129,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc129)
  have h133 : Ready e a s133 133 := h129.move pc129 l129 df129 m129 .rax (by simp [sysvCalleeSaved])
    r129 (by rw [r129 _ (by decide)];exact h129.slot)
  have x129 : s133.regs.get .rax = addr (activation a idx) := by exact d129.trans (readWord (s:=s129) (itemAligned he hi (off:=104) (by decide) (by decide)).fit (show u64At s129.mem.read (source a idx+104) = activation a idx from by rw [b129];exact (read.read (Nat.le_of_lt hi) (itemAligned he hi (off:=104) (by decide) (by decide)).toInput).trans (rowValues he hi).1))
  have b133 : s133.mem.read = s.mem.read := by rw [m129]
  generalize st133 : step i133 s133 = s136
  obtain ⟨pc133,l133,df133,m133,cf133,zf133,r133⟩ := exec133 h133.live st133.symm
  have p133 := single ha h133 i133 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st133.symm (xs:=[]) rfl
  have h136 : Ready e a s136 136 := h133.store pc133 l133 df133 r133 (by unfold Frame;rw [m133];exact h133.frame) rfl
  have b136 : s136.mem.read = s.mem.read := by rw [m133];exact b133
  obtain ⟨s138,h138,p136,m136,r136⟩ := branch136 ha h136 (current a ≤ activation a idx) (by
      simp [Cc.eval,cf133];rw [x129,r129 .r8 (by decide),gr8,addrVal (show activation a idx < 2^64 by rw [← (rowValues he hi).1];exact GetIndexForNewBuilder.u64At_lt _ _),addrVal (currentLt a)])
  have b138 : s138.mem.read = s.mem.read := by rw [m136];exact b136
  exact ⟨_,
    h138,
    ((p129.join p133).join p136),
    b138,
    (by rw [r136, r133, r129 .rdi (by decide), grdi]),
    (by rw [r136, r133, r129 .rsi (by decide), grsi]),
    (by rw [r136, r133, r129 .rdx (by decide), grdx]),
    (by rw [r136, r133, r129 .rcx (by decide), grcx]),
    (by rw [r136, r133, r129 .r8 (by decide), gr8]),
    (by rw [r136, r133, r129 .r9 (by decide), gr9]),
    (by rw [r136, r133, r129 .r10 (by decide), gr10]),
    (by rw [r136, r133, r129 .r11 (by decide), gr11])⟩

end Lantern.Proofs.X86_64.ProcessInactivityUpdates

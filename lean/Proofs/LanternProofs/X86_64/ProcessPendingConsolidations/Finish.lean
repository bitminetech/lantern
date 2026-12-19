import LanternProofs.ConsolidationsArithmetic
import LanternProofs.ConsolidationsFold
import LanternProofs.X86_64.ProcessPendingConsolidations.Branches

namespace Lantern.Proofs.X86_64.ProcessPendingConsolidations

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.ProcessPendingConsolidations
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.ProcessPendingConsolidations
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)

variable {xs : Array UInt64}
variable {j : Nat}
def finishLog (e : Env) (a : Args) : Log := [
    entry e 154 (i154 a.mode),
    entry e 161 i161,
    entry e 164 i164]

def finishData (_e : Env) (a : Args) : List DataAccess := [
    rd (queueField a+8) 8]


theorem runFinish (ha : admitted e m a) (he : Entry m a)
    (read : Progress m a s.mem.read xs)
    (h : Ready e a s 154)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (ticket a idx))
    (grdx : s.regs.get .rdx = addr (a.count - idx))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr8 : s.regs.get .r8 = addr (following a)) :
    ∃ t, Ready e a t (if a.count - idx = a.count then 216 else 166) ∧
      Segment e s t (finishLog e a) (finishData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr (ticket a idx) ∧
      t.regs.get .rdx = addr (a.count - idx) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .r8 = addr (following a) := by
  let s154 := s
  have h154 : Ready e a s154 154 := h
  have b154 : s154.mem.read = s.mem.read := rfl
  generalize st154 : step (i154 a.mode) s154 = s161
  obtain ⟨pc154,l154,df154,m154,d154,r154⟩ := exec154 a.mode h154.live st154.symm
  have loc154 : s154.regs.get .rdi + addr (queueOffset a.mode + 8) = addr (queueField a+8) := by rw [grdi];unfold queueField;rw [Nat.add_assoc];exact (BitVec.ofNat_add _ _).symm
  erw [loc154] at d154
  have p154 := single ha h154 (i154 a.mode) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st154.symm
    (xs:=[rd (queueField a+8) 8]) (by generalize a.mode = pr at loc154 ⊢; cases pr <;> simp [accessOf,dataAccesses,operandAccess,i154,Ea.addr,Ea.offset,rd,wr,Size.bytes,queueOffset,validatorsOffset,GetEligibleValidatorIndices.valRef,Mode.preset,GetIndexForNewBuilder.slotsPerEpoch,GetIndexForNewBuilder.toEthLibPreset] at loc154 ⊢ <;> exact loc154)
  have h161 : Ready e a s161 161 := h154.move pc154 l154 df154 m154 .rax (by simp [sysvCalleeSaved])
    r154 (by rw [r154 _ (by decide)];exact h154.slot)
  have x154 : s161.regs.get .rax = addr (a.count) := by exact d154.trans (readWord (s:=s154) (queueSpan he (off:=8) (by decide)).fit (show u64At s154.mem.read (queueField a+8) = a.count from by rw [b154];exact (read.read (queueSpan he (off:=8) (by decide)).toInput).trans he.pendingCount))
  have b161 : s161.mem.read = s.mem.read := by rw [m154]
  generalize st161 : step i161 s161 = s164
  obtain ⟨pc161,l161,df161,m161,cf161,zf161,r161⟩ := exec161 h161.live st161.symm
  have p161 := single ha h161 i161 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st161.symm (xs:=[]) rfl
  have h164 : Ready e a s164 164 := h161.store pc161 l161 df161 r161 (by unfold Frame;rw [m161];exact h161.frame) rfl
  have b164 : s164.mem.read = s.mem.read := by rw [m161];exact b161
  obtain ⟨s166,h166,p164,m164,r164⟩ := branch164 ha h164 (a.count - idx = a.count) (by
      simp only [Cc.eval,zf161];rw [r154 .rdx (by decide),grdx,x154];exact wordEq (remainingLt he idx) (countLt he))
  have b166 : s166.mem.read = s.mem.read := by rw [m164];exact b164
  exact ⟨_,
    h166,
    ((p154.join p161).join p164),
    b166,
    (by rw [r164, r161, r154 .rdi (by decide), grdi]),
    (by rw [r164, r161, r154 .rsi (by decide), grsi]),
    (by rw [r164, r161, r154 .rdx (by decide), grdx]),
    (by rw [r164, r161, r154 .rcx (by decide), grcx]),
    (by rw [r164, r161, r154 .r8 (by decide), gr8])⟩

end Lantern.Proofs.X86_64.ProcessPendingConsolidations

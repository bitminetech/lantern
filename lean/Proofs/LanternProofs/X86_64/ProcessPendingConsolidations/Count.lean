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
def countLog (e : Env) (a : Args) : Log := [
    entry e 166 (i166 a.mode)]

def countData (_e : Env) (a : Args) : List DataAccess := [
    wr (queueField a+8) 8]


theorem runCount (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a s 166)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (ticket a idx))
    (grdx : s.regs.get .rdx = addr (a.count - idx))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr8 : s.regs.get .r8 = addr (following a)) :
    ∃ t, Ready e a t 173 ∧
      Segment e s t (countLog e a) (countData e a) ∧
      Wrote s.mem.read t.mem.read (queueField a+8) 8 (a.count - idx) ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr (ticket a idx) ∧
      t.regs.get .rdx = addr (a.count - idx) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .r8 = addr (following a) := by
  let s166 := s
  have h166 : Ready e a s166 166 := h
  have b166 : s166.mem.read = s.mem.read := rfl
  generalize st166 : step (i166 a.mode) s166 = s173
  obtain ⟨pc166,l166,df166,m166,r166⟩ := exec166 a.mode h166.live st166.symm
  have loc166 : s166.regs.get .rdi + addr (queueOffset a.mode + 8) = addr (queueField a+8) := by rw [grdi];unfold queueField;rw [Nat.add_assoc];exact (BitVec.ofNat_add _ _).symm
  erw [loc166] at m166
  have p166 := single ha h166 (i166 a.mode) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st166.symm
    (xs:=[wr (queueField a+8) 8]) (by generalize a.mode = pr at loc166 ⊢; cases pr <;> simp [accessOf,dataAccesses,operandAccess,i166,Ea.addr,Ea.offset,rd,wr,Size.bytes,queueOffset,validatorsOffset,GetEligibleValidatorIndices.valRef,Mode.preset,GetIndexForNewBuilder.slotsPerEpoch,GetIndexForNewBuilder.toEthLibPreset] at loc166 ⊢ <;> exact loc166)
  obtain ⟨fr166,data166,same166⟩ := publish (t:=s173) h166.frame (countSpan he).fit
    (countSpan he).wr (n:=a.count - idx) (remainingLt he _) (by rw [m166,grdx])
  have wr166 : Wrote s166.mem.read s173.mem.read (queueField a+8) 8 (a.count - idx) := ⟨data166.2,same166⟩
  have h173 : Ready e a s173 173 := h166.store pc166 l166 df166 r166 fr166 rfl
  rw [b166] at wr166
  have b173 := wr166
  exact ⟨_,
    h173,
    p166,
    b173,
    (by rw [r166, grdi]),
    (by rw [r166, grsi]),
    (by rw [r166, grdx]),
    (by rw [r166, grcx]),
    (by rw [r166, gr8])⟩

end Lantern.Proofs.X86_64.ProcessPendingConsolidations

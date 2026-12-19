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
def compactLog (e : Env) (a : Args) : Log := [
    entry e 173 (i173 a.mode),
    entry e 180 i180]

def compactData (_e : Env) (a : Args) : List DataAccess := [
    rd (queueField a) 8]


theorem runCompact (ha : admitted e m a) (he : Entry m a)
    (load : u64At s.mem.read (queueField a) = a.pending)
    (h : Ready e a s 173)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (ticket a idx))
    (grdx : s.regs.get .rdx = addr (a.count - idx))
    (grcx : s.regs.get .rcx = addr (a.out))
    (_gr8 : s.regs.get .r8 = addr (following a)) :
    ∃ t, Ready e a t 183 ∧
      Segment e s t (compactLog e a) (compactData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (ticket a 0) ∧
      t.regs.get .rsi = addr (ticket a idx) ∧
      t.regs.get .rdx = addr (a.count - idx) ∧
      t.regs.get .rcx = addr (a.out) := by
  let s173 := s
  have h173 : Ready e a s173 173 := h
  have b173 : s173.mem.read = s.mem.read := rfl
  generalize st173 : step (i173 a.mode) s173 = s180
  obtain ⟨pc173,l173,df173,m173,d173,r173⟩ := exec173 a.mode h173.live st173.symm
  have loc173 : s173.regs.get .rdi + addr (queueOffset a.mode) = addr (queueField a) := by rw [grdi];exact (BitVec.ofNat_add _ _).symm
  erw [loc173] at d173
  have p173 := single ha h173 (i173 a.mode) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st173.symm
    (xs:=[rd (queueField a) 8]) (by generalize a.mode = pr at loc173 ⊢; cases pr <;> simp [accessOf,dataAccesses,operandAccess,i173,Ea.addr,Ea.offset,rd,wr,Size.bytes,queueOffset,validatorsOffset,GetEligibleValidatorIndices.valRef,Mode.preset,GetIndexForNewBuilder.slotsPerEpoch,GetIndexForNewBuilder.toEthLibPreset] at loc173 ⊢ <;> exact loc173)
  have h180 : Ready e a s180 180 := h173.move pc173 l173 df173 m173 .rax (by simp [sysvCalleeSaved])
    r173 (by rw [r173 _ (by decide)];exact h173.slot)
  have x173 : s180.regs.get .rax = addr (a.pending) := by exact d173.trans (readWord (s:=s173) (queueSpan he (off:=0) (by decide)).fit (show u64At s173.mem.read (queueField a) = a.pending from by rw [b173];exact load))
  have b180 : s180.mem.read = s.mem.read := by rw [m173]
  generalize st180 : step i180 s180 = s183
  obtain ⟨pc180,l180,df180,m180,d180,r180⟩ := exec180 h180.live st180.symm
  have p180 := single ha h180 i180 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st180.symm (xs:=[]) rfl
  have h183 : Ready e a s183 183 := h180.move pc180 l180 df180 m180 .rdi (by simp [sysvCalleeSaved])
    r180 (by rw [r180 _ (by decide)];exact h180.slot)
  have x180 : s183.regs.get .rdi = addr (ticket a 0) := by rw [d180,r173 .rdi (by decide),grdi,x173];exact (BitVec.ofNat_add (a.state) (a.pending)).symm
  have b183 : s183.mem.read = s.mem.read := by rw [m180];exact b180
  exact ⟨_,
    h183,
    (p173.join p180),
    b183,
    x180,
    (by rw [r180 .rsi (by decide), r173 .rsi (by decide), grsi]),
    (by rw [r180 .rdx (by decide), r173 .rdx (by decide), grdx]),
    (by rw [r180 .rcx (by decide), r173 .rcx (by decide), grcx])⟩

end Lantern.Proofs.X86_64.ProcessPendingConsolidations

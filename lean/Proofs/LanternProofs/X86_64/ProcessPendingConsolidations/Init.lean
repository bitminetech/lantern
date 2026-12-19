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
def initLog (e : Env) (a : Args) : Log := [
    entry e 0 i0,
    entry e 4 (i4 a.mode),
    entry e 8 i8,
    entry e 12 (i12 a.mode),
    entry e 19 i19,
    entry e 22 (i22 a.mode)]

def initData (_e : Env) (a : Args) : List DataAccess := [
    rd (a.state+48) 8,
    rd (queueField a) 8,
    rd (queueField a+8) 8]


theorem runInit (ha : admitted e m a) (he : Entry m a)
    (read : Progress m a s.mem.read xs)
    (h : Ready e a s 0)
    (grdi : s.regs.get .rdi = addr (a.state))
    (_grsi : s.regs.get .rsi = addr (a.config))
    (_grdx : s.regs.get .rdx = addr (a.scratch))
    (grcx : s.regs.get .rcx = addr (a.out)) :
    ∃ t, Ready e a t 29 ∧
      Segment e s t (initLog e a) (initData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr (ticket a 0) ∧
      t.regs.get .rdx = addr (a.count) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .r8 = addr (following a) := by
  let s0 := s
  have h0 : Ready e a s0 0 := h
  have b0 : s0.mem.read = s.mem.read := rfl
  generalize st0 : step i0 s0 = s4
  obtain ⟨pc0,l0,df0,m0,d0,r0⟩ := exec0 h0.live st0.symm
  have loc0 : s0.regs.get .rdi + 48 = addr (a.state+48) := by rw [grdi];exact (BitVec.ofNat_add (a.state) 48).symm
  erw [loc0] at d0
  have p0 := single ha h0 i0 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st0.symm
    (xs:=[rd (a.state+48) 8]) (by simp [accessOf,dataAccesses,operandAccess,i0,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc0)
  have h4 : Ready e a s4 4 := h0.move pc0 l0 df0 m0 .r8 (by simp [sysvCalleeSaved])
    r0 (by rw [r0 _ (by decide)];exact h0.slot)
  have x0 : s4.regs.get .r8 = addr (a.slot.toNat) := by exact d0.trans (readWord (s:=s0) (slotSpan he).fit (show u64At s0.mem.read (a.state+48) = a.slot.toNat from by rw [b0];exact (read.read (slotSpan he).toInput).trans he.validators.slotEq))
  have b4 : s4.mem.read = s.mem.read := by rw [m0]
  generalize st4 : step (i4 a.mode) s4 = s8
  obtain ⟨pc4,l4,df4,m4,d4,r4⟩ := exec4 a.mode h4.live st4.symm
  have p4 := single ha h4 (i4 a.mode) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st4.symm (xs:=[]) rfl
  have h8 : Ready e a s8 8 := h4.move pc4 l4 df4 m4 .r8 (by simp [sysvCalleeSaved])
    r4 (by rw [r4 _ (by decide)];exact h4.slot)
  have x4 : s8.regs.get .r8 = addr (current a) := by rw [d4,x0,slotShift]
  have b8 : s8.mem.read = s.mem.read := by rw [m4];exact b4
  generalize st8 : step i8 s8 = s12
  obtain ⟨pc8,l8,df8,m8,d8,r8⟩ := exec8 h8.live st8.symm
  have p8 := single ha h8 i8 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st8.symm (xs:=[]) rfl
  have h12 : Ready e a s12 12 := h8.move pc8 l8 df8 m8 .r8 (by simp [sysvCalleeSaved])
    r8 (by rw [r8 _ (by decide)];exact h8.slot)
  have x8 : s12.regs.get .r8 = addr (following a) := by rw [d8,x4];exact (BitVec.ofNat_add (current a) 1).symm
  have b12 : s12.mem.read = s.mem.read := by rw [m8];exact b8
  generalize st12 : step (i12 a.mode) s12 = s19
  obtain ⟨pc12,l12,df12,m12,d12,r12⟩ := exec12 a.mode h12.live st12.symm
  have loc12 : s12.regs.get .rdi + addr (queueOffset a.mode) = addr (queueField a) := by rw [r8 .rdi (by decide),r4 .rdi (by decide),r0 .rdi (by decide),grdi];exact (BitVec.ofNat_add _ _).symm
  erw [loc12] at d12
  have p12 := single ha h12 (i12 a.mode) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st12.symm
    (xs:=[rd (queueField a) 8]) (by generalize a.mode = pr at loc12 ⊢; cases pr <;> simp [accessOf,dataAccesses,operandAccess,i12,Ea.addr,Ea.offset,rd,wr,Size.bytes,queueOffset,validatorsOffset,GetEligibleValidatorIndices.valRef,Mode.preset,GetIndexForNewBuilder.slotsPerEpoch,GetIndexForNewBuilder.toEthLibPreset] at loc12 ⊢ <;> exact loc12)
  have h19 : Ready e a s19 19 := h12.move pc12 l12 df12 m12 .rsi (by simp [sysvCalleeSaved])
    r12 (by rw [r12 _ (by decide)];exact h12.slot)
  have x12 : s19.regs.get .rsi = addr (a.pending) := by exact d12.trans (readWord (s:=s12) (queueSpan he (off:=0) (by decide)).fit (show u64At s12.mem.read (queueField a) = a.pending from by rw [b12];exact (read.read (queueSpan he (off:=0) (by decide)).toInput).trans he.pendingOffset))
  have b19 : s19.mem.read = s.mem.read := by rw [m12];exact b12
  generalize st19 : step i19 s19 = s22
  obtain ⟨pc19,l19,df19,m19,d19,r19⟩ := exec19 h19.live st19.symm
  have p19 := single ha h19 i19 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st19.symm (xs:=[]) rfl
  have h22 : Ready e a s22 22 := h19.move pc19 l19 df19 m19 .rsi (by simp [sysvCalleeSaved])
    r19 (by rw [r19 _ (by decide)];exact h19.slot)
  have x19 : s22.regs.get .rsi = addr (ticket a 0) := by rw [d19,r12 .rdi (by decide),r8 .rdi (by decide),r4 .rdi (by decide),r0 .rdi (by decide),grdi,x12,BitVec.add_comm];exact (BitVec.ofNat_add (a.state) (a.pending)).symm
  have b22 : s22.mem.read = s.mem.read := by rw [m19];exact b19
  generalize st22 : step (i22 a.mode) s22 = s29
  obtain ⟨pc22,l22,df22,m22,d22,r22⟩ := exec22 a.mode h22.live st22.symm
  have loc22 : s22.regs.get .rdi + addr (queueOffset a.mode + 8) = addr (queueField a+8) := by rw [r19 .rdi (by decide),r12 .rdi (by decide),r8 .rdi (by decide),r4 .rdi (by decide),r0 .rdi (by decide),grdi];unfold queueField;rw [Nat.add_assoc];exact (BitVec.ofNat_add _ _).symm
  erw [loc22] at d22
  have p22 := single ha h22 (i22 a.mode) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st22.symm
    (xs:=[rd (queueField a+8) 8]) (by generalize a.mode = pr at loc22 ⊢; cases pr <;> simp [accessOf,dataAccesses,operandAccess,i22,Ea.addr,Ea.offset,rd,wr,Size.bytes,queueOffset,validatorsOffset,GetEligibleValidatorIndices.valRef,Mode.preset,GetIndexForNewBuilder.slotsPerEpoch,GetIndexForNewBuilder.toEthLibPreset] at loc22 ⊢ <;> exact loc22)
  have h29 : Ready e a s29 29 := h22.move pc22 l22 df22 m22 .rdx (by simp [sysvCalleeSaved])
    r22 (by rw [r22 _ (by decide)];exact h22.slot)
  have x22 : s29.regs.get .rdx = addr (a.count) := by exact d22.trans (readWord (s:=s22) (queueSpan he (off:=8) (by decide)).fit (show u64At s22.mem.read (queueField a+8) = a.count from by rw [b22];exact (read.read (queueSpan he (off:=8) (by decide)).toInput).trans he.pendingCount))
  have b29 : s29.mem.read = s.mem.read := by rw [m22];exact b22
  exact ⟨_,
    h29,
    (((((p0.join p4).join p8).join p12).join p19).join p22),
    b29,
    (by rw [r22 .rdi (by decide), r19 .rdi (by decide), r12 .rdi (by decide), r8 .rdi (by decide), r4 .rdi (by decide), r0 .rdi (by decide), grdi]),
    (by rw [r22 .rsi (by decide), x19]),
    x22,
    (by rw [r22 .rcx (by decide), r19 .rcx (by decide), r12 .rcx (by decide), r8 .rcx (by decide), r4 .rcx (by decide), r0 .rcx (by decide), grcx]),
    (by rw [r22 .r8 (by decide), r19 .r8 (by decide), r12 .r8 (by decide), x8])⟩

end Lantern.Proofs.X86_64.ProcessPendingConsolidations

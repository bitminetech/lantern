import LanternProofs.ProcessBuilderExitRequest.Access
import LanternProofs.X86_64.ProcessBuilderExitRequest.Extra

namespace Lantern.Proofs.X86_64.ProcessBuilderExitRequest

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.ProcessBuilderExitRequest
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.ProcessBuilderExitRequest
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {pos acc : Nat}

def initLog (e : Env) (a : Args) : Log := [
    entry e 0 (i0 a.preset),
    entry e 7 i7,
    entry e 10 (i10 a.preset),
    entry e 17 i17]

def initData (_e : Env) (a : Args) : List DataAccess := [
    rd (field a) 8,
    rd (field a+8) 8]


theorem runInit (ha : admitted e m a) (he : Entry m a)
    (_hp : permitted a (.init))
    (orig : s.mem.read = m)
    (h : Ready e a s 0)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (a.request))
    (grdx : s.regs.get .rdx = addr (a.config))
    (gr8 : s.regs.get .r8 = addr (a.out)) :
    ∃ t, Ready e a t 20 ∧
      Segment e s t (initLog e a) (initData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr (a.request) ∧
      t.regs.get .rdx = addr (a.config) ∧
      t.regs.get .rcx = addr (a.size-0) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (record a 0) ∧
      t.regs.get .r10 = addr (0) := by
  let s0 := s
  have h0 : Ready e a s0 0 := h
  have b0 : s0.mem.read = s.mem.read := rfl
  generalize st0 : step (i0 a.preset) s0 = s7
  obtain ⟨pc0,l0,df0,m0,d0,r0⟩ := exec0 a.preset h0.live st0.symm
  have loc0 : s0.regs.get .rdi + addr (IsActiveBuilder.buildersOffset a.preset) = addr (field a) := by rw [grdi];exact plusAddr _ _ _ rfl
  erw [loc0] at d0
  have p0 := single ha h0 (i0 a.preset) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st0.symm
    (xs:=[rd (field a) 8]) (by generalize a.preset = pr at loc0 ⊢; cases pr <;> simp [accessOf,dataAccesses,operandAccess,i0,Ea.addr,Ea.offset,Scale.toVal,rd,wr,Size.bytes,IsActiveBuilder.buildersOffset,IsActiveBuilder.finalizedCheckpointEpochOffset,GetPendingBalanceToWithdrawForBuilder.builderPendingPaymentsOffset,GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsOffset] at loc0 ⊢ <;> exact loc0)
  have h7 : Ready e a s7 7 := h0.move pc0 l0 df0 m0 .r9 (by simp [sysvCalleeSaved])
    r0 (by rw [r0 _ (by decide)];exact h0.slot)
  have x0 : s7.regs.get .r9 = addr (a.offset) := by exact d0.trans (readWord (s:=s0) (fieldSpan he).fit (show u64At s0.mem.read (field a) = a.offset from by rw [b0,orig];exact he.offset))
  have b7 : s7.mem.read = s.mem.read := by rw [m0]
  generalize st7 : step i7 s7 = s10
  obtain ⟨pc7,l7,df7,m7,d7,r7⟩ := exec7 h7.live st7.symm
  have p7 := single ha h7 i7 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st7.symm (xs:=[]) rfl
  have h10 : Ready e a s10 10 := h7.move pc7 l7 df7 m7 .r9 (by simp [sysvCalleeSaved])
    r7 (by rw [r7 _ (by decide)];exact h7.slot)
  have x7 : s10.regs.get .r9 = addr (a.offset+a.state) := by rw [d7,x0,r0 .rdi (by decide),grdi];exact (plusAddr _ _ _ rfl)
  have b10 : s10.mem.read = s.mem.read := by rw [m7];exact b7
  generalize st10 : step (i10 a.preset) s10 = s17
  obtain ⟨pc10,l10,df10,m10,d10,r10⟩ := exec10 a.preset h10.live st10.symm
  have loc10 : s10.regs.get .rdi + addr (IsActiveBuilder.buildersOffset a.preset + 8) = addr (field a+8) := by rw [r7 .rdi (by decide),r0 .rdi (by decide),grdi];exact plusAddr _ _ _ (Nat.add_assoc _ _ _).symm
  erw [loc10] at d10
  have p10 := single ha h10 (i10 a.preset) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st10.symm
    (xs:=[rd (field a+8) 8]) (by generalize a.preset = pr at loc10 ⊢; cases pr <;> simp [accessOf,dataAccesses,operandAccess,i10,Ea.addr,Ea.offset,Scale.toVal,rd,wr,Size.bytes,IsActiveBuilder.buildersOffset,IsActiveBuilder.finalizedCheckpointEpochOffset,GetPendingBalanceToWithdrawForBuilder.builderPendingPaymentsOffset,GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsOffset] at loc10 ⊢ <;> exact loc10)
  have h17 : Ready e a s17 17 := h10.move pc10 l10 df10 m10 .rcx (by simp [sysvCalleeSaved])
    r10 (by rw [r10 _ (by decide)];exact h10.slot)
  have x10 : s17.regs.get .rcx = addr (a.size) := by exact d10.trans (readWord (s:=s10) (sizeSpan he).fit (show u64At s10.mem.read (field a+8) = a.size from by rw [b10,orig];exact he.size))
  have b17 : s17.mem.read = s.mem.read := by rw [m10];exact b10
  generalize st17 : step i17 s17 = s20
  obtain ⟨pc17,l17,df17,m17,d17,r17⟩ := exec17 h17.live st17.symm
  have p17 := single ha h17 i17 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st17.symm (xs:=[]) rfl
  have h20 : Ready e a s20 20 := h17.move pc17 l17 df17 m17 .r10 (by simp [sysvCalleeSaved])
    r17 (by rw [r17 _ (by decide)];exact h17.slot)
  have x17 : s20.regs.get .r10 = addr (0) := by exact d17
  have b20 : s20.mem.read = s.mem.read := by rw [m17];exact b17
  exact ⟨_,
    h20,
    (((p0.join p7).join p10).join p17),
    b20,
    (by rw [r17 .rdi (by decide), r10 .rdi (by decide), r7 .rdi (by decide), r0 .rdi (by decide), grdi]),
    (by rw [r17 .rsi (by decide), r10 .rsi (by decide), r7 .rsi (by decide), r0 .rsi (by decide), grsi]),
    (by rw [r17 .rdx (by decide), r10 .rdx (by decide), r7 .rdx (by decide), r0 .rdx (by decide), grdx]),
    (by rw [r17 .rcx (by decide),x10];rfl),
    (by rw [r17 .r8 (by decide), r10 .r8 (by decide), r7 .r8 (by decide), r0 .r8 (by decide), gr8]),
    (by rw [r17 .r9 (by decide),r10 .r9 (by decide),x7];apply congrArg addr;unfold record;omega),
    x17⟩

end Lantern.Proofs.X86_64.ProcessBuilderExitRequest

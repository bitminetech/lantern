import LanternProofs.BuilderPaymentsArithmetic
import LanternProofs.BuilderPaymentsRotation
import LanternProofs.X86_64.ProcessBuilderPendingPayments.Branches

namespace Lantern.Proofs.X86_64.ProcessBuilderPendingPayments

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.ProcessBuilderPendingPayments
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.ProcessBuilderPendingPayments
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)

variable {acc : Nat}
def roomLog (e : Env) (a : Args) : Log := [
    entry e 0 (i0 a.preset),
    entry e 7 (i7 a.preset),
    entry e 14 (i14 a.preset),
    entry e 21 i21,
    entry e 24 i24,
    entry e 28 i28,
    entry e 31 i31,
    entry e 34 i34,
    entry e 38 i38,
    entry e 41 i41,
    entry e 44 (i44 a.preset),
    entry e 49 i49,
    entry e 52 i52]

def roomData (_e : Env) (a : Args) : List DataAccess := [
    rd (header a) 8,
    rd (header a+8) 8,
    rd (header a+16) 8]


theorem runRoom (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read = m)
    (h : Ready e a s 0)
    (grdi : s.regs.get .rdi = addr (a.state))
    (_grsi : s.regs.get .rsi = addr (a.config))
    (grdx : s.regs.get .rdx = addr (a.scratch))
    (grcx : s.regs.get .rcx = addr (a.out)) :
    ∃ t, Ready e a t (if room a < 40*slots a then 352 else 58) ∧
      Segment e s t (roomLog e a) (roomData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .r9 = addr (used a) ∧
      t.regs.get .r10 = addr (a.count) ∧
      t.regs.get .rdx = addr (a.scratch) := by
  let s0 := s
  have h0 : Ready e a s0 0 := h
  have b0 : s0.mem.read = s.mem.read := rfl
  generalize st0 : step (i0 a.preset) s0 = s7
  obtain ⟨pc0,l0,df0,m0,d0,r0⟩ := exec0 a.preset h0.live st0.symm
  have loc0 : s0.regs.get .rdi + addr (payOffset a.preset + 112*BuilderPaymentQuorum.slots a.preset) = addr (header a) := by rw [grdi];apply plusAddr;unfold header pay slots;omega
  erw [loc0] at d0
  have p0 := single ha h0 (i0 a.preset) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st0.symm
    (xs:=[rd (header a) 8]) (by generalize a.preset = pr at loc0 ⊢; cases pr <;> simp [accessOf,dataAccesses,operandAccess,i0,Ea.addr,Ea.offset,rd,wr,Size.bytes,payOffset,GetTotalActiveBalance.validatorsOffset,BuilderPaymentQuorum.slots,GetIndexForNewBuilder.slotsPerEpoch,GetIndexForNewBuilder.toEthLibPreset] at loc0 ⊢ <;> exact loc0)
  have h7 : Ready e a s7 7 := h0.move pc0 l0 df0 m0 .r9 (by simp [sysvCalleeSaved])
    r0 (by rw [r0 _ (by decide)];exact h0.slot)
  have x0 : s7.regs.get .r9 = addr (a.start) := by exact d0.trans (readWord (s:=s0) (headerSpan he (off:=0) (by decide)).fit (show u64At s0.mem.read (header a) = a.start from by rw [b0,orig];exact he.start))
  have b7 : s7.mem.read = s.mem.read := by rw [m0]
  generalize st7 : step (i7 a.preset) s7 = s14
  obtain ⟨pc7,l7,df7,m7,d7,r7⟩ := exec7 a.preset h7.live st7.symm
  have loc7 : s7.regs.get .rdi + addr (payOffset a.preset + 112*BuilderPaymentQuorum.slots a.preset + 8) = addr (header a+8) := by rw [r0 .rdi (by decide),grdi];apply plusAddr;unfold header pay slots;omega
  erw [loc7] at d7
  have p7 := single ha h7 (i7 a.preset) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st7.symm
    (xs:=[rd (header a+8) 8]) (by generalize a.preset = pr at loc7 ⊢; cases pr <;> simp [accessOf,dataAccesses,operandAccess,i7,Ea.addr,Ea.offset,rd,wr,Size.bytes,payOffset,GetTotalActiveBalance.validatorsOffset,BuilderPaymentQuorum.slots,GetIndexForNewBuilder.slotsPerEpoch,GetIndexForNewBuilder.toEthLibPreset] at loc7 ⊢ <;> exact loc7)
  have h14 : Ready e a s14 14 := h7.move pc7 l7 df7 m7 .r10 (by simp [sysvCalleeSaved])
    r7 (by rw [r7 _ (by decide)];exact h7.slot)
  have x7 : s14.regs.get .r10 = addr (a.count) := by exact d7.trans (readWord (s:=s7) (headerSpan he (off:=8) (by decide)).fit (show u64At s7.mem.read (header a+8) = a.count from by rw [b7,orig];exact he.count))
  have b14 : s14.mem.read = s.mem.read := by rw [m7];exact b7
  generalize st14 : step (i14 a.preset) s14 = s21
  obtain ⟨pc14,l14,df14,m14,d14,r14⟩ := exec14 a.preset h14.live st14.symm
  have loc14 : s14.regs.get .rdi + addr (payOffset a.preset + 112*BuilderPaymentQuorum.slots a.preset + 16) = addr (header a+16) := by rw [r7 .rdi (by decide),r0 .rdi (by decide),grdi];apply plusAddr;unfold header pay slots;omega
  erw [loc14] at d14
  have p14 := single ha h14 (i14 a.preset) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st14.symm
    (xs:=[rd (header a+16) 8]) (by generalize a.preset = pr at loc14 ⊢; cases pr <;> simp [accessOf,dataAccesses,operandAccess,i14,Ea.addr,Ea.offset,rd,wr,Size.bytes,payOffset,GetTotalActiveBalance.validatorsOffset,BuilderPaymentQuorum.slots,GetIndexForNewBuilder.slotsPerEpoch,GetIndexForNewBuilder.toEthLibPreset] at loc14 ⊢ <;> exact loc14)
  have h21 : Ready e a s21 21 := h14.move pc14 l14 df14 m14 .r8 (by simp [sysvCalleeSaved])
    r14 (by rw [r14 _ (by decide)];exact h14.slot)
  have x14 : s21.regs.get .r8 = addr (a.stop) := by exact d14.trans (readWord (s:=s14) (headerSpan he (off:=16) (by decide)).fit (show u64At s14.mem.read (header a+16) = a.stop from by rw [b14,orig];exact he.stop))
  have b21 : s21.mem.read = s.mem.read := by rw [m14];exact b14
  generalize st21 : step i21 s21 = s24
  obtain ⟨pc21,l21,df21,m21,d21,r21⟩ := exec21 h21.live st21.symm
  have p21 := single ha h21 i21 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st21.symm (xs:=[]) rfl
  have h24 : Ready e a s24 24 := h21.move pc21 l21 df21 m21 .rax (by simp [sysvCalleeSaved])
    r21 (by rw [r21 _ (by decide)];exact h21.slot)
  have x21 : s24.regs.get .rax = addr (a.count) := by rw [d21,r14 .r10 (by decide),x7]
  have b24 : s24.mem.read = s.mem.read := by rw [m21];exact b21
  generalize st24 : step i24 s24 = s28
  obtain ⟨pc24,l24,df24,m24,d24,r24⟩ := exec24 h24.live st24.symm
  have p24 := single ha h24 i24 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st24.symm (xs:=[]) rfl
  have h28 : Ready e a s28 28 := h24.move pc24 l24 df24 m24 .rax (by simp [sysvCalleeSaved])
    r24 (by rw [r24 _ (by decide)];exact h24.slot)
  have x24 : s28.regs.get .rax = addr (32*(a.count)) := by rw [d24,x21,leftShift,Nat.mul_comm]
  have b28 : s28.mem.read = s.mem.read := by rw [m24];exact b24
  generalize st28 : step i28 s28 = s31
  obtain ⟨pc28,l28,df28,m28,d28,r28⟩ := exec28 h28.live st28.symm
  have p28 := single ha h28 i28 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st28.symm (xs:=[]) rfl
  have h31 : Ready e a s31 31 := h28.move pc28 l28 df28 m28 .r9 (by simp [sysvCalleeSaved])
    r28 (by rw [r28 _ (by decide)];exact h28.slot)
  have x28 : s31.regs.get .r9 = addr (a.start+32*a.count) := by rw [d28,r24 .r9 (by decide),r21 .r9 (by decide),r14 .r9 (by decide),r7 .r9 (by decide),x0,x24];exact plusAddr (a.start) (32*(a.count)) (a.start+32*a.count) (by omega)
  have b31 : s31.mem.read = s.mem.read := by rw [m28];exact b28
  generalize st31 : step i31 s31 = s34
  obtain ⟨pc31,l31,df31,m31,d31,r31⟩ := exec31 h31.live st31.symm
  have p31 := single ha h31 i31 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st31.symm (xs:=[]) rfl
  have h34 : Ready e a s34 34 := h31.move pc31 l31 df31 m31 .rax (by simp [sysvCalleeSaved])
    r31 (by rw [r31 _ (by decide)];exact h31.slot)
  have x31 : s34.regs.get .rax = addr (a.count) := by rw [d31,r28 .r10 (by decide),r24 .r10 (by decide),r21 .r10 (by decide),r14 .r10 (by decide),x7]
  have b34 : s34.mem.read = s.mem.read := by rw [m31];exact b31
  generalize st34 : step i34 s34 = s38
  obtain ⟨pc34,l34,df34,m34,d34,r34⟩ := exec34 h34.live st34.symm
  have p34 := single ha h34 i34 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st34.symm (xs:=[]) rfl
  have h38 : Ready e a s38 38 := h34.move pc34 l34 df34 m34 .rax (by simp [sysvCalleeSaved])
    r34 (by rw [r34 _ (by decide)];exact h34.slot)
  have x34 : s38.regs.get .rax = addr (8*(a.count)) := by rw [d34,x31,leftShift,Nat.mul_comm]
  have b38 : s38.mem.read = s.mem.read := by rw [m34];exact b34
  generalize st38 : step i38 s38 = s41
  obtain ⟨pc38,l38,df38,m38,d38,r38⟩ := exec38 h38.live st38.symm
  have p38 := single ha h38 i38 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st38.symm (xs:=[]) rfl
  have h41 : Ready e a s41 41 := h38.move pc38 l38 df38 m38 .r9 (by simp [sysvCalleeSaved])
    r38 (by rw [r38 _ (by decide)];exact h38.slot)
  have x38 : s41.regs.get .r9 = addr (used a) := by rw [d38,r34 .r9 (by decide),r31 .r9 (by decide),x28,x34];exact plusAddr (a.start+32*a.count) (8*(a.count)) (used a) (by unfold used;omega)
  have b41 : s41.mem.read = s.mem.read := by rw [m38];exact b38
  generalize st41 : step i41 s41 = s44
  obtain ⟨pc41,l41,df41,m41,d41,r41⟩ := exec41 h41.live st41.symm
  have p41 := single ha h41 i41 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st41.symm (xs:=[]) rfl
  have h44 : Ready e a s44 44 := h41.move pc41 l41 df41 m41 .r8 (by simp [sysvCalleeSaved])
    r41 (by rw [r41 _ (by decide)];exact h41.slot)
  have x41 : s44.regs.get .r8 = addr (room a) := by rw [d41,r38 .r8 (by decide),r34 .r8 (by decide),r31 .r8 (by decide),r28 .r8 (by decide),r24 .r8 (by decide),r21 .r8 (by decide),x14,x38,addrDiff he.live];rfl
  have b44 : s44.mem.read = s.mem.read := by rw [m41];exact b41
  generalize st44 : step (i44 a.preset) s44 = s49
  obtain ⟨pc44,l44,df44,m44,d44,r44⟩ := exec44 a.preset h44.live st44.symm
  have p44 := single ha h44 (i44 a.preset) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st44.symm (xs:=[]) rfl
  have h49 : Ready e a s49 49 := h44.move pc44 l44 df44 m44 .rax (by simp [sysvCalleeSaved])
    r44 (by rw [r44 _ (by decide)];exact h44.slot)
  have x44 : s49.regs.get .rax = addr (40*slots a) := by rw [d44];unfold slots;generalize a.preset = pr;cases pr <;> rfl
  have b49 : s49.mem.read = s.mem.read := by rw [m44];exact b44
  generalize st49 : step i49 s49 = s52
  obtain ⟨pc49,l49,df49,m49,cf49,zf49,r49⟩ := exec49 h49.live st49.symm
  have p49 := single ha h49 i49 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st49.symm (xs:=[]) rfl
  have h52 : Ready e a s52 52 := h49.store pc49 l49 df49 r49 (by unfold Frame;rw [m49];exact h49.frame) rfl
  have b52 : s52.mem.read = s.mem.read := by rw [m49];exact b49
  obtain ⟨s58,h58,p52,m52,r52⟩ := branch52 ha h52 (room a < 40*slots a) (by
      simp only [Cc.eval,cf49,decide_eq_true_eq];erw [r44 .r8 (by decide),x41,x44,addrVal (roomLt he),addrVal (slotsLt a)])
  have b58 : s58.mem.read = s.mem.read := by rw [m52];exact b52
  exact ⟨_,
    h58,
    ((((((((((((p0.join p7).join p14).join p21).join p24).join p28).join p31).join p34).join p38).join p41).join p44).join p49).join p52),
    b58,
    (by rw [r52, r49, r44 .rdi (by decide), r41 .rdi (by decide), r38 .rdi (by decide), r34 .rdi (by decide), r31 .rdi (by decide), r28 .rdi (by decide), r24 .rdi (by decide), r21 .rdi (by decide), r14 .rdi (by decide), r7 .rdi (by decide), r0 .rdi (by decide), grdi]),
    (by rw [r52, r49, r44 .rcx (by decide), r41 .rcx (by decide), r38 .rcx (by decide), r34 .rcx (by decide), r31 .rcx (by decide), r28 .rcx (by decide), r24 .rcx (by decide), r21 .rcx (by decide), r14 .rcx (by decide), r7 .rcx (by decide), r0 .rcx (by decide), grcx]),
    (by rw [r52, r49, r44 .r9 (by decide), r41 .r9 (by decide), x38]),
    (by rw [r52, r49, r44 .r10 (by decide), r41 .r10 (by decide), r38 .r10 (by decide), r34 .r10 (by decide), r31 .r10 (by decide), r28 .r10 (by decide), r24 .r10 (by decide), r21 .r10 (by decide), r14 .r10 (by decide), x7]),
    (by rw [r52, r49, r44 .rdx (by decide), r41 .rdx (by decide), r38 .rdx (by decide), r34 .rdx (by decide), r31 .rdx (by decide), r28 .rdx (by decide), r24 .rdx (by decide), r21 .rdx (by decide), r14 .rdx (by decide), r7 .rdx (by decide), r0 .rdx (by decide), grdx])⟩

end Lantern.Proofs.X86_64.ProcessBuilderPendingPayments

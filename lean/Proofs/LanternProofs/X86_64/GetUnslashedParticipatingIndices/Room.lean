import LanternProofs.ParticipationMatching
import LanternProofs.GetUnslashedParticipatingIndices
import LanternProofs.X86_64.GetUnslashedParticipatingIndices.Branches

namespace Lantern.Proofs.X86_64.GetUnslashedParticipatingIndices

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetUnslashedParticipatingIndices
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.GetUnslashedParticipatingIndices
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {j : Nat}

def roomLog (e : Env) (a : Args) : Log := [
    entry e 0 (i0 a.preset),
    entry e 7 i7,
    entry e 10 i10,
    entry e 14 i14,
    entry e 18 i18,
    entry e 21 i21]

def roomData (_e : Env) (a : Args) : List DataAccess := [
    rd (field a+8) 8,
    rd (a.out) 8]


theorem runRoom (ha : admitted e m a) (he : Entry m a)
    (read : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s.mem.read)
    (h : Ready e a s 0)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (a.bitPtr))
    (grdx : s.regs.get .rdx = addr (a.epochPtr))
    (grcx : s.regs.get .rcx = addr (a.scratch))
    (gr8 : s.regs.get .r8 = addr (a.out)) :
    ∃ t, Ready e a t (if a.room < extent a then 213 else 27) ∧
      Segment e s t (roomLog e a) (roomData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr (a.bitPtr) ∧
      t.regs.get .rdx = addr (a.epochPtr) ∧
      t.regs.get .rcx = addr (a.scratch) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (a.validators) ∧
      t.regs.get .rax = addr (extent a) := by
  let s0 := s
  have h0 : Ready e a s0 0 := h
  have b0 : s0.mem.read = s.mem.read := rfl
  generalize st0 : step (i0 a.preset) s0 = s7
  obtain ⟨pc0,l0,df0,m0,d0,r0⟩ := exec0 a.preset h0.live st0.symm
  have loc0 : s0.regs.get .rdi + addr (validatorsOffset a.preset + 8) = addr (field a+8) := by rw [grdi];unfold field;rw [Nat.add_assoc];exact (BitVec.ofNat_add _ _).symm
  erw [loc0] at d0
  have p0 := single ha h0 (i0 a.preset) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st0.symm
    (xs:=[rd (field a+8) 8]) (by generalize a.preset = pr at loc0 ⊢; cases pr <;> simp [accessOf,dataAccesses,operandAccess,i0,Ea.addr,Ea.offset,rd,wr,Size.bytes,flagsOffset,validatorsOffset,GetIndexForNewBuilder.slotsPerEpoch,GetIndexForNewBuilder.toEthLibPreset] at loc0 ⊢ <;> exact loc0)
  have h7 : Ready e a s7 7 := h0.move pc0 l0 df0 m0 .r9 (by simp [sysvCalleeSaved])
    r0 (by rw [r0 _ (by decide)];exact h0.slot)
  have x0 : s7.regs.get .r9 = addr (a.validators) := by exact d0.trans (readWord (s:=s0) (fieldSpan he (off:=8) (by decide) (by decide)).fit (show u64At s0.mem.read (field a+8) = a.validators from by rw [b0];exact (read.read he (fieldSpan he (off:=8) (by decide) (by decide)).toInput).trans he.length))
  have b7 : s7.mem.read = s.mem.read := by rw [m0]
  generalize st7 : step i7 s7 = s10
  obtain ⟨pc7,l7,df7,m7,d7,r7⟩ := exec7 h7.live st7.symm
  have p7 := single ha h7 i7 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st7.symm (xs:=[]) rfl
  have h10 : Ready e a s10 10 := h7.move pc7 l7 df7 m7 .rax (by simp [sysvCalleeSaved])
    r7 (by rw [r7 _ (by decide)];exact h7.slot)
  have x7 : s10.regs.get .rax = addr (a.validators) := by rw [d7,x0]
  have b10 : s10.mem.read = s.mem.read := by rw [m7];exact b7
  generalize st10 : step i10 s10 = s14
  obtain ⟨pc10,l10,df10,m10,d10,r10⟩ := exec10 h10.live st10.symm
  have p10 := single ha h10 i10 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st10.symm (xs:=[]) rfl
  have h14 : Ready e a s14 14 := h10.move pc10 l10 df10 m10 .rax (by simp [sysvCalleeSaved])
    r10 (by rw [r10 _ (by decide)];exact h10.slot)
  have x10 : s14.regs.get .rax = addr (a.validators*8) := by rw [d10,x7,leftShift]
  have b14 : s14.mem.read = s.mem.read := by rw [m10];exact b10
  generalize st14 : step i14 s14 = s18
  obtain ⟨pc14,l14,df14,m14,d14,r14⟩ := exec14 h14.live st14.symm
  have p14 := single ha h14 i14 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st14.symm (xs:=[]) rfl
  have h18 : Ready e a s18 18 := h14.move pc14 l14 df14 m14 .rax (by simp [sysvCalleeSaved])
    r14 (by rw [r14 _ (by decide)];exact h14.slot)
  have x14 : s18.regs.get .rax = addr (extent a) := by rw [d14,x10];exact (BitVec.ofNat_add (a.validators*8) 24).symm
  have b18 : s18.mem.read = s.mem.read := by rw [m14];exact b14
  generalize st18 : step i18 s18 = s21
  obtain ⟨pc18,l18,df18,m18,cf18,zf18,r18⟩ := exec18 h18.live st18.symm
  have loc18 : s18.regs.get .r8 = addr (a.out) := by rw [r14 .r8 (by decide),r10 .r8 (by decide),r7 .r8 (by decide),r0 .r8 (by decide),gr8]

  have p18 := single ha h18 i18 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st18.symm
    (xs:=[rd (a.out) 8]) (by simp [accessOf,dataAccesses,operandAccess,i18,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc18)
  have load18 := readWord (s:=s18) (roomSpan he).fit (show u64At s18.mem.read (a.out) = a.room from by rw [b18];exact (read.read he (roomSpan he).toInput).trans he.outSize)
  have h21 : Ready e a s21 21 := h18.store pc18 l18 df18 r18 (by unfold Frame;rw [m18];exact h18.frame) rfl
  have b21 : s21.mem.read = s.mem.read := by rw [m18];exact b18
  obtain ⟨s27,h27,p21,m21,r21⟩ := branch21 ha h21 (a.room < extent a) (by
      simp only [Cc.eval,cf18,decide_eq_true_eq];erw [loc18,load18,x14,addrVal he.roomLt,addrVal (show extent a < 2^64 by have := sizeLt he;unfold need at this;omega)])
  have b27 : s27.mem.read = s.mem.read := by rw [m21];exact b21
  exact ⟨_,
    h27,
    (((((p0.join p7).join p10).join p14).join p18).join p21),
    b27,
    (by rw [r21, r18, r14 .rdi (by decide), r10 .rdi (by decide), r7 .rdi (by decide), r0 .rdi (by decide), grdi]),
    (by rw [r21, r18, r14 .rsi (by decide), r10 .rsi (by decide), r7 .rsi (by decide), r0 .rsi (by decide), grsi]),
    (by rw [r21, r18, r14 .rdx (by decide), r10 .rdx (by decide), r7 .rdx (by decide), r0 .rdx (by decide), grdx]),
    (by rw [r21, r18, r14 .rcx (by decide), r10 .rcx (by decide), r7 .rcx (by decide), r0 .rcx (by decide), grcx]),
    (by rw [r21, r18, r14 .r8 (by decide), r10 .r8 (by decide), r7 .r8 (by decide), r0 .r8 (by decide), gr8]),
    (by rw [r21, r18, r14 .r9 (by decide), r10 .r9 (by decide), r7 .r9 (by decide), x0]),
    (by rw [r21, r18, x14])⟩

end Lantern.Proofs.X86_64.GetUnslashedParticipatingIndices

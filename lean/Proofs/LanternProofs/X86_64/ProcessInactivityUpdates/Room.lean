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
def roomLog (e : Env) (a : Args) : Log := [
    entry e 0 (i0 a.preset),
    entry e 7 i7,
    entry e 10 i10,
    entry e 13 i13,
    entry e 16 i16,
    entry e 20 i20,
    entry e 26 i26,
    entry e 29 i29]

def roomData (_e : Env) (a : Args) : List DataAccess := [
    rd (field a+8) 8,
    rd (a.scratch) 8]


theorem runRoom (ha : admitted e m a) (he : Entry m a)
    (read : Progress m a s.mem.read 0)
    (h : Ready e a s 0)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (a.config))
    (grdx : s.regs.get .rdx = addr (a.scratch))
    (grcx : s.regs.get .rcx = addr (a.out)) :
    ∃ t, Ready e a t (if a.capacity < need a then 269 else 35) ∧
      Segment e s t (roomLog e a) (roomData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr (a.config) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .r11 = addr (a.validators) := by
  let s0 := s
  have h0 : Ready e a s0 0 := h
  have b0 : s0.mem.read = s.mem.read := rfl
  generalize st0 : step (i0 a.preset) s0 = s7
  obtain ⟨pc0,l0,df0,m0,d0,r0⟩ := exec0 a.preset h0.live st0.symm
  have loc0 : s0.regs.get .rdi + addr (validatorsOffset a.preset + 8) = addr (field a+8) := by rw [grdi];unfold field;rw [Nat.add_assoc];exact (BitVec.ofNat_add _ _).symm
  erw [loc0] at d0
  have p0 := single ha h0 (i0 a.preset) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st0.symm
    (xs:=[rd (field a+8) 8]) (by generalize a.preset = pr at loc0 ⊢; cases pr <;> simp [accessOf,dataAccesses,operandAccess,i0,Ea.addr,Ea.offset,rd,wr,Size.bytes,flagsOffset,validatorsOffset,GetIndexForNewBuilder.slotsPerEpoch,GetIndexForNewBuilder.toEthLibPreset] at loc0 ⊢ <;> exact loc0)
  have h7 : Ready e a s7 7 := h0.move pc0 l0 df0 m0 .r11 (by simp [sysvCalleeSaved])
    r0 (by rw [r0 _ (by decide)];exact h0.slot)
  have x0 : s7.regs.get .r11 = addr (a.validators) := by exact d0.trans (readWord (s:=s0) (fieldSpan he (off:=8) (by decide)).fit (show u64At s0.mem.read (field a+8) = a.validators from by rw [b0];exact (read.read (Nat.zero_le _) (fieldSpan he (off:=8) (by decide)).toInput).trans he.validators.countEq))
  have b7 : s7.mem.read = s.mem.read := by rw [m0]
  generalize st7 : step i7 s7 = s10
  obtain ⟨pc7,l7,df7,m7,d7,r7⟩ := exec7 h7.live st7.symm
  have p7 := single ha h7 i7 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st7.symm (xs:=[]) rfl
  have h10 : Ready e a s10 10 := h7.move pc7 l7 df7 m7 .rax (by simp [sysvCalleeSaved])
    r7 (by rw [r7 _ (by decide)];exact h7.slot)
  have x7 : s10.regs.get .rax = addr (a.validators) := by rw [d7,x0]
  have b10 : s10.mem.read = s.mem.read := by rw [m7];exact b7
  generalize st10 : step i10 s10 = s13
  obtain ⟨pc10,l10,df10,m10,d10,r10⟩ := exec10 h10.live st10.symm
  have p10 := single ha h10 i10 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st10.symm (xs:=[]) rfl
  have h13 : Ready e a s13 13 := h10.move pc10 l10 df10 m10 .rax (by simp [sysvCalleeSaved])
    r10 (by rw [r10 _ (by decide)];exact h10.slot)
  have x10 : s13.regs.get .rax = addr (a.validators+a.validators) := by rw [d10,x7,r7 .r11 (by decide),x0];exact (BitVec.ofNat_add (a.validators) (a.validators)).symm
  have b13 : s13.mem.read = s.mem.read := by rw [m10];exact b10
  generalize st13 : step i13 s13 = s16
  obtain ⟨pc13,l13,df13,m13,d13,r13⟩ := exec13 h13.live st13.symm
  have p13 := single ha h13 i13 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st13.symm (xs:=[]) rfl
  have h16 : Ready e a s16 16 := h13.move pc13 l13 df13 m13 .rax (by simp [sysvCalleeSaved])
    r13 (by rw [r13 _ (by decide)];exact h13.slot)
  have x13 : s16.regs.get .rax = addr (a.validators+a.validators+a.validators) := by rw [d13,x10,r10 .r11 (by decide),r7 .r11 (by decide),x0];exact (BitVec.ofNat_add (a.validators+a.validators) (a.validators)).symm
  have b16 : s16.mem.read = s.mem.read := by rw [m13];exact b13
  generalize st16 : step i16 s16 = s20
  obtain ⟨pc16,l16,df16,m16,d16,r16⟩ := exec16 h16.live st16.symm
  have p16 := single ha h16 i16 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st16.symm (xs:=[]) rfl
  have h20 : Ready e a s20 20 := h16.move pc16 l16 df16 m16 .rax (by simp [sysvCalleeSaved])
    r16 (by rw [r16 _ (by decide)];exact h16.slot)
  have x16 : s20.regs.get .rax = addr ((a.validators+a.validators+a.validators)*8) := by rw [d16,x13,leftShift]
  have b20 : s20.mem.read = s.mem.read := by rw [m16];exact b16
  generalize st20 : step i20 s20 = s26
  obtain ⟨pc20,l20,df20,m20,d20,r20⟩ := exec20 h20.live st20.symm
  have p20 := single ha h20 i20 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st20.symm (xs:=[]) rfl
  have h26 : Ready e a s26 26 := h20.move pc20 l20 df20 m20 .rax (by simp [sysvCalleeSaved])
    r20 (by rw [r20 _ (by decide)];exact h20.slot)
  have x20 : s26.regs.get .rax = addr (need a) := by rw [d20,x16,← needEq];exact (BitVec.ofNat_add ((a.validators+a.validators+a.validators)*8) 1048648).symm
  have b26 : s26.mem.read = s.mem.read := by rw [m20];exact b20
  generalize st26 : step i26 s26 = s29
  obtain ⟨pc26,l26,df26,m26,cf26,zf26,r26⟩ := exec26 h26.live st26.symm
  have loc26 : s26.regs.get .rdx = addr (a.scratch) := by rw [r20 .rdx (by decide),r16 .rdx (by decide),r13 .rdx (by decide),r10 .rdx (by decide),r7 .rdx (by decide),r0 .rdx (by decide),grdx]

  have p26 := single ha h26 i26 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st26.symm
    (xs:=[rd (a.scratch) 8]) (by simp [accessOf,dataAccesses,operandAccess,i26,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc26)
  have load26 := readWord (s:=s26) (scratchSpan he).fit (show u64At s26.mem.read (a.scratch) = a.capacity from by rw [b26];exact (read.read (Nat.zero_le _) (scratchSpan he).toInput).trans he.validators.sizeEq)
  have h29 : Ready e a s29 29 := h26.store pc26 l26 df26 r26 (by unfold Frame;rw [m26];exact h26.frame) rfl
  have b29 : s29.mem.read = s.mem.read := by rw [m26];exact b26
  obtain ⟨s35,h35,p29,m29,r29⟩ := branch29 ha h29 (a.capacity < need a) (by
      simp only [Cc.eval,cf26,decide_eq_true_eq];erw [loc26,load26,x20,addrVal (workLt he),addrVal (sizeLt he)])
  have b35 : s35.mem.read = s.mem.read := by rw [m29];exact b29
  exact ⟨_,
    h35,
    (((((((p0.join p7).join p10).join p13).join p16).join p20).join p26).join p29),
    b35,
    (by rw [r29, r26, r20 .rdi (by decide), r16 .rdi (by decide), r13 .rdi (by decide), r10 .rdi (by decide), r7 .rdi (by decide), r0 .rdi (by decide), grdi]),
    (by rw [r29, r26, r20 .rsi (by decide), r16 .rsi (by decide), r13 .rsi (by decide), r10 .rsi (by decide), r7 .rsi (by decide), r0 .rsi (by decide), grsi]),
    (by rw [r29, r26, r20 .rcx (by decide), r16 .rcx (by decide), r13 .rcx (by decide), r10 .rcx (by decide), r7 .rcx (by decide), r0 .rcx (by decide), grcx]),
    (by rw [r29, r26, r20 .r11 (by decide), r16 .r11 (by decide), r13 .r11 (by decide), r10 .r11 (by decide), r7 .r11 (by decide), x0])⟩

end Lantern.Proofs.X86_64.ProcessInactivityUpdates

import LanternProofs.AddBuilderScan
import LanternProofs.AddBuilderToRegistry
import LanternProofs.X86_64.AddBuilderToRegistry.Branches

namespace Lantern.Proofs.X86_64.AddBuilderToRegistry

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.AddBuilderToRegistry
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.AddBuilderToRegistry
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}

def initLog (e : Env) (a : Args) : Log := [
    entry e 0 i0,
    entry e 4 (i4 a.preset),
    entry e 8 (i8 a.preset),
    entry e 15 i15,
    entry e 18 (i18 a.preset)]

def initData (_e : Env) (a : Args) : List DataAccess := [
    rd (a.state+48) 8,
    rd (field a) 8,
    rd (field a+8) 8]


theorem runInit (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a s 0) (orig : s.mem.read = m)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (a.key))
    (grdx : s.regs.get .rdx = addr (a.version))
    (grcx : s.regs.get .rcx = addr (a.recipient))
    (gr8 : s.regs.get .r8 = addr (a.amount))
    (gr9 : s.regs.get .r9 = addr (a.slot)) :
    ∃ t, Ready e a t 25 ∧
      Segment e s t (initLog e a) (initData e a) ∧
      t.mem.read = m ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr (a.key) ∧
      t.regs.get .rdx = addr (a.version) ∧
      t.regs.get .rcx = addr (a.recipient) ∧
      t.regs.get .r8 = addr (a.amount) ∧
      t.regs.get .r9 = addr (a.slot) ∧
      t.regs.get .rax = addr (pos a 0) ∧
      t.regs.get .r11 = addr (now m a) ∧
      t.regs.get .r10 = addr (a.count) := by
  let s0 := s
  have h0 : Ready e a s0 0 := h
  have b0 : s0.mem.read = m := orig
  generalize st0 : step i0 s0 = s4
  obtain ⟨pc0,l0,df0,m0,d0,r0⟩ := exec0 h0.live st0.symm
  have loc0 : s0.regs.get .rdi + 48 = addr (a.state+48) := by rw [grdi];exact (BitVec.ofNat_add _ _).symm
  rw [loc0] at d0
  have p0 := single ha h0 i0 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st0.symm
    (xs:=[rd (a.state+48) 8]) (by simp [accessOf,dataAccesses,operandAccess,i0,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc0)
  have h4 : Ready e a s4 4 := h0.move pc0 l0 df0 m0 .r11 (by simp [sysvCalleeSaved])
    r0 (by rw [r0 _ (by decide)];exact h0.slot)
  have x0 : s4.regs.get .r11 = addr (u64At m (a.state+48)) := by exact d0.trans (readWord (s:=s0) (slotSpan he).fit (show u64At s0.mem.read (a.state+48) = u64At m (a.state+48) from by rw [b0]))
  have b4 : s4.mem.read = m := by rw [m0];exact b0
  generalize st4 : step (i4 a.preset) s4 = s8
  obtain ⟨pc4,l4,df4,m4,d4,r4⟩ := exec4 a.preset h4.live st4.symm
  have p4 := single ha h4 (i4 a.preset) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st4.symm (xs:=[]) rfl
  have h8 : Ready e a s8 8 := h4.move pc4 l4 df4 m4 .r11 (by simp [sysvCalleeSaved])
    r4 (by rw [r4 _ (by decide)];exact h4.slot)
  have x4 : s8.regs.get .r11 = addr (now m a) := by rw [d4,x0,nowShift]
  have b8 : s8.mem.read = m := by rw [m4];exact b4
  generalize st8 : step (i8 a.preset) s8 = s15
  obtain ⟨pc8,l8,df8,m8,d8,r8⟩ := exec8 a.preset h8.live st8.symm
  have loc8 : s8.regs.get .rdi + addr (GetIndexForNewBuilder.buildersOffset a.preset) = addr (field a) := by rw [r4 .rdi (by decide),r0 .rdi (by decide),grdi];exact (BitVec.ofNat_add _ _).symm
  rw [loc8] at d8
  have p8 := single ha h8 (i8 a.preset) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st8.symm
    (xs:=[rd (field a) 8]) (by generalize a.preset = pr at loc8 ⊢; cases pr <;> simp [accessOf,dataAccesses,operandAccess,i8,Ea.addr,Ea.offset,rd,wr,Size.bytes,lastField,GetIndexForNewBuilder.buildersOffset,GetIndexForNewBuilder.slotsPerEpoch,GetIndexForNewBuilder.toEthLibPreset] at loc8 ⊢ <;> exact loc8)
  have h15 : Ready e a s15 15 := h8.move pc8 l8 df8 m8 .rax (by simp [sysvCalleeSaved])
    r8 (by rw [r8 _ (by decide)];exact h8.slot)
  have x8 : s15.regs.get .rax = addr (a.offset) := by exact d8.trans (readWord (s:=s8) (fieldSpan he).fit (show u64At s8.mem.read (field a) = a.offset from by rw [b8];exact he.start))
  have b15 : s15.mem.read = m := by rw [m8];exact b8
  generalize st15 : step i15 s15 = s18
  obtain ⟨pc15,l15,df15,m15,d15,r15⟩ := exec15 h15.live st15.symm
  have p15 := single ha h15 i15 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st15.symm (xs:=[]) rfl
  have h18 : Ready e a s18 18 := h15.move pc15 l15 df15 m15 .rax (by simp [sysvCalleeSaved])
    r15 (by rw [r15 _ (by decide)];exact h15.slot)
  have x15 : s18.regs.get .rax = addr (pos a 0) := by rw [d15,x8,r8 .rdi (by decide),r4 .rdi (by decide),r0 .rdi (by decide),grdi,BitVec.add_comm];exact (BitVec.ofNat_add a.state (a.offset)).symm
  have b18 : s18.mem.read = m := by rw [m15];exact b15
  generalize st18 : step (i18 a.preset) s18 = s25
  obtain ⟨pc18,l18,df18,m18,d18,r18⟩ := exec18 a.preset h18.live st18.symm
  have loc18 : s18.regs.get .rdi + addr (GetIndexForNewBuilder.buildersOffset a.preset + 8) = addr (field a+8) := by rw [r15 .rdi (by decide),r8 .rdi (by decide),r4 .rdi (by decide),r0 .rdi (by decide),grdi];unfold field;rw [Nat.add_assoc];exact (BitVec.ofNat_add _ _).symm
  rw [loc18] at d18
  have p18 := single ha h18 (i18 a.preset) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st18.symm
    (xs:=[rd (field a+8) 8]) (by generalize a.preset = pr at loc18 ⊢; cases pr <;> simp [accessOf,dataAccesses,operandAccess,i18,Ea.addr,Ea.offset,rd,wr,Size.bytes,lastField,GetIndexForNewBuilder.buildersOffset,GetIndexForNewBuilder.slotsPerEpoch,GetIndexForNewBuilder.toEthLibPreset] at loc18 ⊢ <;> exact loc18)
  have h25 : Ready e a s25 25 := h18.move pc18 l18 df18 m18 .r10 (by simp [sysvCalleeSaved])
    r18 (by rw [r18 _ (by decide)];exact h18.slot)
  have x18 : s25.regs.get .r10 = addr (a.count) := by exact d18.trans (readWord (s:=s18) (countSpan he).fit (show u64At s18.mem.read (field a+8) = a.count from by rw [b18];exact he.length))
  have b25 : s25.mem.read = m := by rw [m18];exact b18
  exact ⟨_,
    h25,
    ((((p0.join p4).join p8).join p15).join p18),
    b25,
    (by rw [r18 .rdi (by decide), r15 .rdi (by decide), r8 .rdi (by decide), r4 .rdi (by decide), r0 .rdi (by decide), grdi]),
    (by rw [r18 .rsi (by decide), r15 .rsi (by decide), r8 .rsi (by decide), r4 .rsi (by decide), r0 .rsi (by decide), grsi]),
    (by rw [r18 .rdx (by decide), r15 .rdx (by decide), r8 .rdx (by decide), r4 .rdx (by decide), r0 .rdx (by decide), grdx]),
    (by rw [r18 .rcx (by decide), r15 .rcx (by decide), r8 .rcx (by decide), r4 .rcx (by decide), r0 .rcx (by decide), grcx]),
    (by rw [r18 .r8 (by decide), r15 .r8 (by decide), r8 .r8 (by decide), r4 .r8 (by decide), r0 .r8 (by decide), gr8]),
    (by rw [r18 .r9 (by decide), r15 .r9 (by decide), r8 .r9 (by decide), r4 .r9 (by decide), r0 .r9 (by decide), gr9]),
    (by rw [r18 .rax (by decide), x15]),
    (by rw [r18 .r11 (by decide), r15 .r11 (by decide), r8 .r11 (by decide), x4]),
    x18⟩

end Lantern.Proofs.X86_64.AddBuilderToRegistry

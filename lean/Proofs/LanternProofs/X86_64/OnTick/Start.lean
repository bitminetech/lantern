import LanternProofs.OnTickCalc
import LanternProofs.X86_64.OnTick.Basic

namespace Lantern.Proofs.X86_64.OnTick

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.OnTick
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.OnTick
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}



open Lantern.Reference.OnTickPerSlot (slotsPerEpoch)
open Lantern.Reference.ForkDataRoot (Wrote)
def startLog (e : Env) (_a : Args) := [entry e 0 i0, entry e 3 i3, entry e 7 i7, entry e 11 i11, entry e 18 i18, entry e 21 i21]
def startData (_e : Env) (a : Args) : List DataAccess := [rd (loc a 53) 8, rd (loc a 2) 8, rd (loc a 1) 8, rd (loc a 52) 8]

theorem runStart (ha : admitted e m a) (he : Entry m a) (w : Words)
    (h : Ready e a s 0) (bank : Bank m a s.mem.read (w))
    (grdi : s.regs.get .rdi = addr a.store)
    (grsi : s.regs.get .rsi = addr a.time)
    (grdx : s.regs.get .rdx = addr a.verdict) :
    ∃ t, Ready e a t (if w 53 < w 2 then 257 else 27) ∧
      Segment e s t (startLog e a) (startData e a) ∧
      Bank m a t.mem.read (w) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr a.store ∧
      t.regs.get .rdx = addr a.verdict ∧
      t.regs.get .r8 = addr (w 53) ∧
      t.regs.get .rcx = addr (w 2) ∧
      t.regs.get .rax = addr (w 1) ∧
      t.regs.get .r10 = addr (w 52) := by
  let s0 := s
  have h0 : Ready e a s0 0 := h
  have b0 : Bank m a s0.mem.read (w) := bank
  generalize st0 : step i0 s0 = s3
  obtain ⟨pc0,l0,df0,m0,d0,r0⟩ := exec0 h0.live st0.symm
  have loc0 : s0.regs.get .rsi = addr (loc a 53) := by rw [grsi];rfl
  rw [loc0] at d0
  have p0 := single ha h0 i0 rfl (by decide) (by decide) st0.symm
    (xs:=[rd (loc a 53) 8]) (by simp [accessOf,dataAccesses,operandAccess,i0,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc0)
  have h3 : Ready e a s3 3 := h0.move pc0 l0 df0 m0 .r8 (by simp [sysvCalleeSaved])
    r0 (by rw [r0 _ (by decide)];exact h0.slot)
  have x0 : s3.regs.get .r8 = addr (w 53) := by exact d0.trans (readWord (s:=s0) (fit he (i:=53) (by decide)) (show u64At s0.mem.read (loc a 53) = w 53 from b0.value _ (by decide)))
  have b3 : Bank m a s3.mem.read (w) := by rw [m0]; exact b0
  generalize st3 : step i3 s3 = s7
  obtain ⟨pc3,l3,df3,m3,d3,r3⟩ := exec3 h3.live st3.symm
  have loc3 : s3.regs.get .rdi + 16 = addr (loc a 2) := by rw [r0 .rdi (by decide),grdi];exact (BitVec.ofNat_add _ 16).symm
  rw [loc3] at d3
  have p3 := single ha h3 i3 rfl (by decide) (by decide) st3.symm
    (xs:=[rd (loc a 2) 8]) (by simp [accessOf,dataAccesses,operandAccess,i3,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc3)
  have h7 : Ready e a s7 7 := h3.move pc3 l3 df3 m3 .rcx (by simp [sysvCalleeSaved])
    r3 (by rw [r3 _ (by decide)];exact h3.slot)
  have x3 : s7.regs.get .rcx = addr (w 2) := by exact d3.trans (readWord (s:=s3) (fit he (i:=2) (by decide)) (show u64At s3.mem.read (loc a 2) = w 2 from b3.value _ (by decide)))
  have b7 : Bank m a s7.mem.read (w) := by rw [m3]; exact b3
  generalize st7 : step i7 s7 = s11
  obtain ⟨pc7,l7,df7,m7,d7,r7⟩ := exec7 h7.live st7.symm
  have loc7 : s7.regs.get .rdi + 8 = addr (loc a 1) := by rw [r3 .rdi (by decide),r0 .rdi (by decide),grdi];exact (BitVec.ofNat_add _ 8).symm
  rw [loc7] at d7
  have p7 := single ha h7 i7 rfl (by decide) (by decide) st7.symm
    (xs:=[rd (loc a 1) 8]) (by simp [accessOf,dataAccesses,operandAccess,i7,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc7)
  have h11 : Ready e a s11 11 := h7.move pc7 l7 df7 m7 .rax (by simp [sysvCalleeSaved])
    r7 (by rw [r7 _ (by decide)];exact h7.slot)
  have x7 : s11.regs.get .rax = addr (w 1) := by exact d7.trans (readWord (s:=s7) (fit he (i:=1) (by decide)) (show u64At s7.mem.read (loc a 1) = w 1 from b7.value _ (by decide)))
  have b11 : Bank m a s11.mem.read (w) := by rw [m7]; exact b7
  generalize st11 : step i11 s11 = s18
  obtain ⟨pc11,l11,df11,m11,d11,r11⟩ := exec11 h11.live st11.symm
  have loc11 : s11.regs.get .rdi + 416 = addr (loc a 52) := by rw [r7 .rdi (by decide),r3 .rdi (by decide),r0 .rdi (by decide),grdi];exact (BitVec.ofNat_add _ 416).symm
  rw [loc11] at d11
  have p11 := single ha h11 i11 rfl (by decide) (by decide) st11.symm
    (xs:=[rd (loc a 52) 8]) (by simp [accessOf,dataAccesses,operandAccess,i11,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc11)
  have h18 : Ready e a s18 18 := h11.move pc11 l11 df11 m11 .r10 (by simp [sysvCalleeSaved])
    r11 (by rw [r11 _ (by decide)];exact h11.slot)
  have x11 : s18.regs.get .r10 = addr (w 52) := by exact d11.trans (readWord (s:=s11) (fit he (i:=52) (by decide)) (show u64At s11.mem.read (loc a 52) = w 52 from b11.value _ (by decide)))
  have b18 : Bank m a s18.mem.read (w) := by rw [m11]; exact b11
  generalize st18 : step i18 s18 = s21
  obtain ⟨pc18,l18,df18,m18,cf18,r18⟩ := exec18 h18.live st18.symm
  have p18 := single ha h18 i18 rfl (by first | decide | exact of_decide_eq_true rfl) (by first | decide | exact of_decide_eq_true rfl) st18.symm (xs:=[]) rfl
  have h21 : Ready e a s21 21 := h18.store pc18 l18 df18 r18 (by unfold Frame;rw [m18];exact h18.frame) rfl
  have b21 : Bank m a s21.mem.read (w) := by rw [m18]; exact b18
  obtain ⟨s27,h27,p21,m21,r21⟩ := branch21 ha h21 (w 53 < w 2)
    (by simp only [Cc.eval,cf18,r11 .r8 (by decide),r7 .r8 (by decide),r3 .r8 (by decide),x0,r11 .rcx (by decide),r7 .rcx (by decide),x3,s0,val (bound (i:=53) bank (by decide)),val (bound (i:=2) bank (by decide)),Bool.not_eq_true',
      decide_eq_true_eq,decide_eq_false_iff_not,Nat.not_lt])
  have b27 : Bank m a s27.mem.read (w) := by rw [m21]; exact b21
  exact ⟨_,
    h27,
    (((((p0.join p3).join p7).join p11).join p18).join p21),
    b27,
    by rw [m21,m18,m11,m7,m3,m0],
    (by rw [r21, r18, r11 .rdi (by decide), r7 .rdi (by decide), r3 .rdi (by decide), r0 .rdi (by decide), grdi]),
    (by rw [r21, r18, r11 .rdx (by decide), r7 .rdx (by decide), r3 .rdx (by decide), r0 .rdx (by decide), grdx]),
    (by rw [r21, r18, r11 .r8 (by decide), r7 .r8 (by decide), r3 .r8 (by decide), x0]),
    (by rw [r21, r18, r11 .rcx (by decide), r7 .rcx (by decide), x3]),
    (by rw [r21, r18, r11 .rax (by decide), x7]),
    (by rw [r21, r18, x11])⟩

end Lantern.Proofs.X86_64.OnTick

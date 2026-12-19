import LanternProofs.GetBuilderWithdrawals
import LanternProofs.X86_64.GetBuilderWithdrawals.Branches

namespace Lantern.Proofs.X86_64.GetBuilderWithdrawals

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetBuilderWithdrawals
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.GetBuilderWithdrawals
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}

def gateLog (e : Env) (a : Args) : Log := [
    entry e 0 i0,
    entry e 4 (i4 a.preset),
    entry e 11 i11,
    entry e 14 i14]

def gateData (_e : Env) (a : Args) : List DataAccess := [
    rd (a.prior+16) 8]


theorem runGate (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a s 0) (orig : s.mem.read = m)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (a.number))
    (grdx : s.regs.get .rdx = addr (a.prior))
    (grcx : s.regs.get .rcx = addr (a.out)) :
    ∃ t, Ready e a t (if limit a < a.used then 185 else 20) ∧
      Segment e s t (gateLog e a) (gateData e a) ∧
      t.mem.read = m ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr (a.number) ∧
      t.regs.get .rdx = addr (limit a) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .r8 = addr (a.used) := by
  let s0 := s
  have h0 : Ready e a s0 0 := h
  have b0 : s0.mem.read = m := orig
  generalize st0 : step i0 s0 = s4
  obtain ⟨pc0,l0,df0,m0,d0,r0⟩ := exec0 h0.live st0.symm
  have loc0 : s0.regs.get .rdx + 16 = addr (a.prior+16) := by rw [grdx];exact (BitVec.ofNat_add (a.prior) 16).symm
  rw [loc0] at d0
  have p0 := single ha h0 i0 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st0.symm
    (xs:=[rd (a.prior+16) 8]) (by simp [accessOf,dataAccesses,operandAccess,i0,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc0)
  have h4 : Ready e a s4 4 := h0.move pc0 l0 df0 m0 .r8 (by simp [sysvCalleeSaved])
    r0 (by rw [r0 _ (by decide)];exact h0.slot)
  have x0 : s4.regs.get .r8 = addr (a.used) := by exact d0.trans (readWord (s:=s0) (priorSpan he).fit (show u64At s0.mem.read (a.prior+16) = a.used from by rw [b0];exact he.priorSize))
  have b4 : s4.mem.read = m := by rw [m0];exact b0
  generalize st4 : step (i4 a.preset) s4 = s11
  obtain ⟨pc4,l4,df4,m4,d4,r4⟩ := exec4 a.preset h4.live st4.symm
  have p4 := single ha h4 (i4 a.preset) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st4.symm (xs:=[]) rfl
  have h11 : Ready e a s11 11 := h4.move pc4 l4 df4 m4 .rdx (by simp [sysvCalleeSaved])
    r4 (by rw [r4 _ (by decide)];exact h4.slot)
  have x4 : s11.regs.get .rdx = addr (limit a) := by rw [d4];unfold limit maxCount;cases a.preset <;> rfl
  have b11 : s11.mem.read = m := by rw [m4];exact b4
  generalize st11 : step i11 s11 = s14
  obtain ⟨pc11,l11,df11,m11,zf11,r11⟩ := exec11 h11.live st11.symm
  have p11 := single ha h11 i11 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st11.symm (xs:=[]) rfl
  have h14 : Ready e a s14 14 := h11.store pc11 l11 df11 r11 (by unfold Frame;rw [m11];exact h11.frame) rfl
  have b14 : s14.mem.read = m := by rw [m11];exact b11
  obtain ⟨s20,h20,p14,m14,r14⟩ := branch14 ha h14 (limit a < a.used) (by
      simp only [Cc.eval,zf11,decide_eq_true_eq];rw [x4,r4 .r8 (by decide),x0,AddBuilderToRegistry.addrVal (limitLt a),AddBuilderToRegistry.addrVal (he.usedLt)])
  have b20 : s20.mem.read = m := by rw [m14];exact b14
  exact ⟨_,
    h20,
    (((p0.join p4).join p11).join p14),
    b20,
    (by rw [r14, r11, r4 .rdi (by decide), r0 .rdi (by decide), grdi]),
    (by rw [r14, r11, r4 .rsi (by decide), r0 .rsi (by decide), grsi]),
    (by rw [r14, r11, x4]),
    (by rw [r14, r11, r4 .rcx (by decide), r0 .rcx (by decide), grcx]),
    (by rw [r14, r11, r4 .r8 (by decide), x0])⟩

end Lantern.Proofs.X86_64.GetBuilderWithdrawals

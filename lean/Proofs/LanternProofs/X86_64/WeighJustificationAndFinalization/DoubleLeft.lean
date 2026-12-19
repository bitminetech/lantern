import LanternProofs.JustificationSpans
import LanternProofs.X86_64.WeighJustificationAndFinalization.CpuLemmas

namespace Lantern.Proofs.X86_64.WeighJustificationAndFinalization

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.WeighJustificationAndFinalization
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.WeighJustificationAndFinalization
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {src : Nat}

def doubleleftLog (e : Env) (_a : Args) : Log := [
    entry e 0 i0,
    entry e 3 i3,
    entry e 6 i6,
    entry e 9 i9]

def doubleleftData (_e : Env) (a : Args) : List DataAccess := [
    rd (a.prevPtr) 8]


theorem runDoubleLeft (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read = m)
    (h : Ready e a s 0)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (a.totalPtr))
    (grdx : s.regs.get .rdx = addr (a.prevPtr))
    (grcx : s.regs.get .rcx = addr (a.currPtr))
    (gr8 : s.regs.get .r8 = addr (a.out)) :
    ∃ t, Ready e a t (if 2^64 ≤ (a.left.toNat+a.left.toNat) then 558 else 15) ∧
      Segment e s t (doubleleftLog e a) (doubleleftData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr (a.totalPtr) ∧
      t.regs.get .rdx = addr (a.left.toNat) ∧
      t.regs.get .rcx = addr (a.currPtr) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .rax = addr ((a.left.toNat+a.left.toNat)) := by
  let s0 := s
  have h0 : Ready e a s0 0 := h
  have b0 : s0.mem.read = s.mem.read := rfl
  generalize st0 : step i0 s0 = s3
  obtain ⟨pc0,l0,df0,m0,d0,r0⟩ := exec0 h0.live st0.symm
  have loc0 : s0.regs.get .rdx = addr (a.prevPtr) := by rw [grdx]
  erw [loc0] at d0
  have p0 := single ha h0 i0 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st0.symm
    (xs:=[rd (a.prevPtr) 8]) (by simp [accessOf,dataAccesses,operandAccess,i0,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc0)
  have h3 : Ready e a s3 3 := h0.move pc0 l0 df0 m0 .rdx (by simp [sysvCalleeSaved])
    r0 (by rw [r0 _ (by decide)];exact h0.slot)
  have x0 : s3.regs.get .rdx = addr (a.left.toNat) := by exact d0.trans (readWord (s:=s0) (prevSpan he).fit (show u64At s0.mem.read (a.prevPtr) = a.left.toNat from by rw [b0,orig];exact he.left))
  have b3 : s3.mem.read = s.mem.read := by rw [m0]
  generalize st3 : step i3 s3 = s6
  obtain ⟨pc3,l3,df3,m3,d3,r3⟩ := exec3 h3.live st3.symm
  have p3 := single ha h3 i3 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st3.symm (xs:=[]) rfl
  have h6 : Ready e a s6 6 := h3.move pc3 l3 df3 m3 .rax (by simp [sysvCalleeSaved])
    r3 (by rw [r3 _ (by decide)];exact h3.slot)
  have x3 : s6.regs.get .rax = addr (a.left.toNat) := by rw [d3,x0]
  have b6 : s6.mem.read = s.mem.read := by rw [m3];exact b3
  generalize st6 : step i6 s6 = s9
  obtain ⟨pc6,l6,df6,m6,cf6,d6,r6⟩ := exec6 h6.live st6.symm
  have p6 := single ha h6 i6 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st6.symm (xs:=[]) rfl
  have h9 : Ready e a s9 9 := h6.move pc6 l6 df6 m6 .rax (by simp [sysvCalleeSaved])
    r6 (by rw [r6 _ (by decide)];exact h6.slot)
  have x6 : s9.regs.get .rax = addr ((a.left.toNat+a.left.toNat)) := by rw [d6,x3,r3 .rdx (by decide),x0];exact plusAddr (a.left.toNat) (a.left.toNat) ((a.left.toNat+a.left.toNat)) (by rfl)
  have b9 : s9.mem.read = s.mem.read := by rw [m6];exact b6
  obtain ⟨s15,h15,p9,m9,r9⟩ := branch9 ha h9 (2^64 ≤ (a.left.toNat+a.left.toNat)) (by
      simp only [Cc.eval,cf6,decide_eq_true_eq];erw [x3,r3 .rdx (by decide),x0,addrVal a.left.toNat_lt])
  have b15 : s15.mem.read = s.mem.read := by rw [m9];exact b9
  exact ⟨_,
    h15,
    (((p0.join p3).join p6).join p9),
    b15,
    (by rw [r9, r6 .rdi (by decide), r3 .rdi (by decide), r0 .rdi (by decide), grdi]),
    (by rw [r9, r6 .rsi (by decide), r3 .rsi (by decide), r0 .rsi (by decide), grsi]),
    (by rw [r9, r6 .rdx (by decide), r3 .rdx (by decide), x0]),
    (by rw [r9, r6 .rcx (by decide), r3 .rcx (by decide), r0 .rcx (by decide), grcx]),
    (by rw [r9, r6 .r8 (by decide), r3 .r8 (by decide), r0 .r8 (by decide), gr8]),
    (by rw [r9, x6])⟩

end Lantern.Proofs.X86_64.WeighJustificationAndFinalization

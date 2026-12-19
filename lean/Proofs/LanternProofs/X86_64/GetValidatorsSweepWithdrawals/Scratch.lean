import LanternProofs.GetValidatorsSweepWithdrawals
import LanternProofs.X86_64.GetValidatorsSweepWithdrawals.Flags

namespace Lantern.Proofs.X86_64.GetValidatorsSweepWithdrawals

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetValidatorsSweepWithdrawals
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.GetValidatorsSweepWithdrawals
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}

open Lantern.Reference.GetBuilderWithdrawals (listBytes maxCount)
open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero)

def scratchLog (e : Env) (a : Args) : Log := [
    entry e 0 i0,
    entry e 3 (i3 a.mode),
    entry e 9 i9]

def scratchData (_e : Env) (a : Args) : List DataAccess := [
    rd (a.scratch) 8]


theorem runScratch (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a s 0) (orig : s.mem.read = m)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (a.number))
    (grdx : s.regs.get .rdx = addr (a.prior))
    (grcx : s.regs.get .rcx = addr (a.scratch))
    (gr8 : s.regs.get .r8 = addr (a.out)) :
    ∃ t, Ready e a t (if a.capacity < need a then 485 else 15) ∧
      Segment e s t (scratchLog e a) (scratchData e a) ∧
      t.mem.read = m ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr (a.number) ∧
      t.regs.get .rdx = addr (a.prior) ∧
      t.regs.get .r8 = addr (a.out) := by
  let s0 := s
  have h0 : Ready e a s0 0 := h
  have b0 : s0.mem.read = m := orig
  generalize st0 : step i0 s0 = s3
  obtain ⟨pc0,l0,df0,m0,d0,r0⟩ := exec0 h0.live st0.symm
  have loc0 : s0.regs.get .rcx = addr (a.scratch) := by rw [grcx]
  rw [loc0] at d0
  have p0 := single ha h0 i0 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st0.symm
    (xs:=[rd (a.scratch) 8]) (by simp [accessOf,dataAccesses,operandAccess,i0,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc0)
  have h3 : Ready e a s3 3 := h0.move pc0 l0 df0 m0 .rax (by simp [sysvCalleeSaved])
    r0 (by rw [r0 _ (by decide)];exact h0.slot)
  have x0 : s3.regs.get .rax = addr (a.capacity) := by exact d0.trans (readWord (s:=s0) (scratchSpan he).fit (show u64At s0.mem.read (a.scratch) = a.capacity from by rw [b0];exact he.size))
  have b3 : s3.mem.read = m := by rw [m0];exact b0
  generalize st3 : step (i3 a.mode) s3 = s9
  obtain ⟨pc3,l3,df3,m3,cf3,zf3,r3⟩ := exec3 a.mode h3.live st3.symm
  have p3 := single ha h3 (i3 a.mode) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st3.symm (xs:=[]) rfl
  have h9 : Ready e a s9 9 := h3.store pc3 l3 df3 r3 (by unfold Frame;rw [m3];exact h3.frame) rfl
  have b9 : s9.mem.read = m := by rw [m3];exact b3
  obtain ⟨s15,h15,p9,m9,r9⟩ := branch9 ha h9 (a.capacity < need a) (by
      simp only [Cc.eval,cf3,decide_eq_true_eq];rw [x0,addrVal he.capLt];unfold need listBytes maxCount;unfold Args.mode;cases a.preset <;> cases a.era <;> rfl)
  have b15 : s15.mem.read = m := by rw [m9];exact b9
  exact ⟨_,
    h15,
    ((p0.join p3).join p9),
    b15,
    (by rw [r9, r3, r0 .rdi (by decide), grdi]),
    (by rw [r9, r3, r0 .rsi (by decide), grsi]),
    (by rw [r9, r3, r0 .rdx (by decide), grdx]),
    (by rw [r9, r3, r0 .r8 (by decide), gr8])⟩

end Lantern.Proofs.X86_64.GetValidatorsSweepWithdrawals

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

def limitLog (e : Env) (a : Args) : Log := [
    entry e 15 i15,
    entry e 19 (i19 a.mode),
    entry e 23 i23]

def limitData (_e : Env) (a : Args) : List DataAccess := [
    rd (a.prior+16) 8]


theorem runLimit (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a s 15) (orig : s.mem.read = m)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (a.number))
    (grdx : s.regs.get .rdx = addr (a.prior))
    (gr8 : s.regs.get .r8 = addr (a.out)) :
    ∃ t, Ready e a t (if limit a-1 < a.used then 491 else 29) ∧
      Segment e s t (limitLog e a) (limitData e a) ∧
      t.mem.read = m ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr (a.number) ∧
      t.regs.get .rdx = addr (a.prior) ∧
      t.regs.get .r8 = addr (a.out) := by
  let s15 := s
  have h15 : Ready e a s15 15 := h
  have b15 : s15.mem.read = m := orig
  generalize st15 : step i15 s15 = s19
  obtain ⟨pc15,l15,df15,m15,d15,r15⟩ := exec15 h15.live st15.symm
  have loc15 : s15.regs.get .rdx + 16 = addr (a.prior+16) := by rw [grdx];exact (BitVec.ofNat_add (a.prior) 16).symm
  rw [loc15] at d15
  have p15 := single ha h15 i15 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st15.symm
    (xs:=[rd (a.prior+16) 8]) (by simp [accessOf,dataAccesses,operandAccess,i15,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc15)
  have h19 : Ready e a s19 19 := h15.move pc15 l15 df15 m15 .rax (by simp [sysvCalleeSaved])
    r15 (by rw [r15 _ (by decide)];exact h15.slot)
  have x15 : s19.regs.get .rax = addr (a.used) := by exact d15.trans (readWord (s:=s15) (priorSpan he (off:=16) (by decide) (by omega)).fit (show u64At s15.mem.read (a.prior+16) = a.used from by rw [b15];exact he.priorSize))
  have b19 : s19.mem.read = m := by rw [m15];exact b15
  generalize st19 : step (i19 a.mode) s19 = s23
  obtain ⟨pc19,l19,df19,m19,cf19,zf19,r19⟩ := exec19 a.mode h19.live st19.symm
  have p19 := single ha h19 (i19 a.mode) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st19.symm (xs:=[]) rfl
  have h23 : Ready e a s23 23 := h19.store pc19 l19 df19 r19 (by unfold Frame;rw [m19];exact h19.frame) rfl
  have b23 : s23.mem.read = m := by rw [m19];exact b19
  obtain ⟨s29,h29,p23,m23,r23⟩ := branch23 ha h23 (limit a-1 < a.used) (by
      rw [above _ _ _ cf19 zf19,x15,addrVal he.usedLt];unfold limit maxCount;unfold Args.mode;cases a.preset <;> cases a.era <;> rfl)
  have b29 : s29.mem.read = m := by rw [m23];exact b23
  exact ⟨_,
    h29,
    ((p15.join p19).join p23),
    b29,
    (by rw [r23, r19, r15 .rdi (by decide), grdi]),
    (by rw [r23, r19, r15 .rsi (by decide), grsi]),
    (by rw [r23, r19, r15 .rdx (by decide), grdx]),
    (by rw [r23, r19, r15 .r8 (by decide), gr8])⟩

end Lantern.Proofs.X86_64.GetValidatorsSweepWithdrawals

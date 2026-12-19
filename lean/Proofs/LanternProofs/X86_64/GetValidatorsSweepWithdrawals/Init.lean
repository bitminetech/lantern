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

def initLog (e : Env) (a : Args) : Log := [
    entry e 29 i29,
    entry e 32 i32,
    entry e 35 i35,
    entry e 43 (i43 a.mode),
    entry e 51 i51,
    entry e 59 i59]

def initData (_e : Env) (a : Args) : List DataAccess := [
    rd (a.number) 8,
    wr (a.out+0) 8,
    wr (a.out+8) 8,
    wr (a.out+16) 8,
    wr (a.out+24) 8,
    wr (a.out+32) 8]


theorem runInit (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a s 29) (orig : s.mem.read = m)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (a.number))
    (grdx : s.regs.get .rdx = addr (a.prior))
    (gr8 : s.regs.get .r8 = addr (a.out)) :
    ∃ t, Ready e a t 67 ∧
      Segment e s t (initLog e a) (initData e a) ∧
      Published m a t.mem.read #[] (UInt64.ofNat a.first) 0 ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rdx = addr (a.prior) ∧
      t.regs.get .r8 = addr (a.out) := by
  let s29 := s
  have h29 : Ready e a s29 29 := h
  have b29 : s29.mem.read = m := orig
  generalize st29 : step i29 s29 = s32
  obtain ⟨pc29,l29,df29,m29,d29,r29⟩ := exec29 h29.live st29.symm
  have loc29 : s29.regs.get .rsi = addr (a.number) := by rw [grsi]
  rw [loc29] at d29
  have p29 := single ha h29 i29 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st29.symm
    (xs:=[rd (a.number) 8]) (by simp [accessOf,dataAccesses,operandAccess,i29,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc29)
  have h32 : Ready e a s32 32 := h29.move pc29 l29 df29 m29 .rax (by simp [sysvCalleeSaved])
    r29 (by rw [r29 _ (by decide)];exact h29.slot)
  have x29 : s32.regs.get .rax = addr (a.first) := by exact d29.trans (readWord (s:=s29) (indexSpan he).fit (show u64At s29.mem.read (a.number) = a.first from by rw [b29];exact he.index))
  have b32 : s32.mem.read = m := by rw [m29];exact b29
  generalize st32 : step i32 s32 = s35
  obtain ⟨pc32,l32,df32,m32,r32⟩ := exec32 h32.live st32.symm
  have loc32 : s32.regs.get .r8 = addr (a.out+0) := by rw [r29 .r8 (by decide),gr8];rfl
  rw [loc32] at m32
  have p32 := single ha h32 i32 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st32.symm
    (xs:=[wr (a.out+0) 8]) (by simp [accessOf,dataAccesses,operandAccess,i32,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc32)
  obtain ⟨fr32,data32,same32⟩ := publish (t:=s35) h32.frame (outSpan he (off:=0) (by decide) (by decide)).fit
    (outSpan he (off:=0) (by decide) (by decide)).wr (n:=a.first) he.firstLt (by rw [m32,x29])
  have wr32 : Wrote s32.mem.read s35.mem.read (a.out+0) 8 (a.first) := ⟨data32.2,same32⟩
  have h35 : Ready e a s35 35 := h32.store pc32 l32 df32 r32 fr32 rfl
  rw [b32] at wr32
  have b35 := (beginChange m).push wr32 (by simp) (by simp)
  generalize st35 : step i35 s35 = s43
  obtain ⟨pc35,l35,df35,m35,r35⟩ := exec35 h35.live st35.symm
  have loc35 : s35.regs.get .r8 + 8 = addr (a.out+8) := by rw [r32,r29 .r8 (by decide),gr8];exact (BitVec.ofNat_add (a.out) 8).symm
  rw [loc35] at m35
  have p35 := single ha h35 i35 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st35.symm
    (xs:=[wr (a.out+8) 8]) (by simp [accessOf,dataAccesses,operandAccess,i35,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc35)
  obtain ⟨fr35,data35,same35⟩ := publish (t:=s43) h35.frame (outSpan he (off:=8) (by decide) (by decide)).fit
    (outSpan he (off:=8) (by decide) (by decide)).wr (n:=0) (by decide) m35
  have wr35 : Wrote s35.mem.read s43.mem.read (a.out+8) 8 (0) := ⟨data35.2,same35⟩
  have h43 : Ready e a s43 43 := h35.store pc35 l35 df35 r35 fr35 rfl
  have b43 := b35.push wr35 (by simp) (by have := he.outFit;have := inside a;simp only [Fits] at *;simp;omega)
  generalize st43 : step (i43 a.mode) s43 = s51
  obtain ⟨pc43,l43,df43,m43,r43⟩ := exec43 a.mode h43.live st43.symm
  have loc43 : s43.regs.get .r8 + 16 = addr (a.out+16) := by rw [r35,r32,r29 .r8 (by decide),gr8];exact (BitVec.ofNat_add (a.out) 16).symm
  rw [loc43] at m43
  have p43 := single ha h43 (i43 a.mode) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st43.symm
    (xs:=[wr (a.out+16) 8]) (by simp [accessOf,dataAccesses,operandAccess,i43,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc43)
  obtain ⟨fr43,data43,same43⟩ := publish (t:=s51) h43.frame (outSpan he (off:=16) (by decide) (by decide)).fit
    (outSpan he (off:=16) (by decide) (by decide)).wr (n:=listBytes a.preset) (sizeLt a) (by rw [m43];unfold listBytes maxCount;unfold Args.mode;cases a.preset <;> cases a.era <;> rfl)
  have wr43 : Wrote s43.mem.read s51.mem.read (a.out+16) 8 (listBytes a.preset) := ⟨data43.2,same43⟩
  have h51 : Ready e a s51 51 := h43.store pc43 l43 df43 r43 fr43 rfl
  have b51 := b43.push wr43 (by simp) (by have := he.outFit;have := inside a;simp only [Fits] at *;simp;omega)
  generalize st51 : step i51 s51 = s59
  obtain ⟨pc51,l51,df51,m51,r51⟩ := exec51 h51.live st51.symm
  have loc51 : s51.regs.get .r8 + 24 = addr (a.out+24) := by rw [r43,r35,r32,r29 .r8 (by decide),gr8];exact (BitVec.ofNat_add (a.out) 24).symm
  rw [loc51] at m51
  have p51 := single ha h51 i51 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st51.symm
    (xs:=[wr (a.out+24) 8]) (by simp [accessOf,dataAccesses,operandAccess,i51,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc51)
  obtain ⟨fr51,data51,same51⟩ := publish (t:=s59) h51.frame (outSpan he (off:=24) (by decide) (by decide)).fit
    (outSpan he (off:=24) (by decide) (by decide)).wr (n:=24) (by decide) m51
  have wr51 : Wrote s51.mem.read s59.mem.read (a.out+24) 8 (24) := ⟨data51.2,same51⟩
  have h59 : Ready e a s59 59 := h51.store pc51 l51 df51 r51 fr51 rfl
  have b59 := b51.push wr51 (by simp) (by have := he.outFit;have := inside a;simp only [Fits] at *;simp;omega)
  generalize st59 : step i59 s59 = s67
  obtain ⟨pc59,l59,df59,m59,r59⟩ := exec59 h59.live st59.symm
  have loc59 : s59.regs.get .r8 + 32 = addr (a.out+32) := by rw [r51,r43,r35,r32,r29 .r8 (by decide),gr8];exact (BitVec.ofNat_add (a.out) 32).symm
  rw [loc59] at m59
  have p59 := single ha h59 i59 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st59.symm
    (xs:=[wr (a.out+32) 8]) (by simp [accessOf,dataAccesses,operandAccess,i59,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc59)
  obtain ⟨fr59,data59,same59⟩ := publish (t:=s67) h59.frame (outSpan he (off:=32) (by decide) (by decide)).fit
    (outSpan he (off:=32) (by decide) (by decide)).wr (n:=0) (by decide) m59
  have wr59 : Wrote s59.mem.read s67.mem.read (a.out+32) 8 (0) := ⟨data59.2,same59⟩
  have h67 : Ready e a s67 67 := h59.store pc59 l59 df59 r59 fr59 rfl
  have b67 := b59.push wr59 (by simp) (by have := he.outFit;have := inside a;simp only [Fits] at *;simp;omega)
  exact ⟨_,
    h67,
    (((((p29.join p32).join p35).join p43).join p51).join p59),
    initial he b67,
    (by rw [r59, r51, r43, r35, r32, r29 .rdi (by decide), grdi]),
    (by rw [r59, r51, r43, r35, r32, r29 .rdx (by decide), grdx]),
    (by rw [r59, r51, r43, r35, r32, r29 .r8 (by decide), gr8])⟩

end Lantern.Proofs.X86_64.GetValidatorsSweepWithdrawals

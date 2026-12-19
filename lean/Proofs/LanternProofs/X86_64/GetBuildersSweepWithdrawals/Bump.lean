import LanternProofs.BuilderSweepArithmetic
import LanternProofs.GetBuildersSweepWithdrawals
import LanternProofs.X86_64.GetBuildersSweepWithdrawals.Flags

namespace Lantern.Proofs.X86_64.GetBuildersSweepWithdrawals

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetBuildersSweepWithdrawals
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.GetBuildersSweepWithdrawals
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Reference.GetBuilderWithdrawals (listBytes maxCount)
open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero)
open Lantern.Reference.GetIndexForNewBuilder (buildersOffset u64At_lt)
open EthLib.Consensus (Withdrawal)
variable {ws : Array Withdrawal} {next : UInt64} {sum : UInt64} {j : Nat}

def bumpLog (e : Env) (_a : Args) : Log := [
    entry e 365 i365,
    entry e 369 i369,
    entry e 373 i373]

def bumpData (_e : Env) (a : Args) : List DataAccess := [
    rd (a.out+32) 8,
    wr (a.out+32) 8]


theorem runBump (ha : admitted e m a) (he : Entry m a)
    {pos : Nat} (space : pos < limit a)
    (count : u64At s.mem.read (a.out+32) = pos)
    (h : Ready e a s 365)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (a.prior))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (idx)) :
    ∃ t, Ready e a t 377 ∧
      Segment e s t (bumpLog e a) (bumpData e a) ∧
      Lantern.Reference.ForkDataRoot.Wrote s.mem.read t.mem.read (a.out+32) 8 (pos+1) ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rdx = addr (a.prior) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (idx) := by
  let s365 := s
  have h365 : Ready e a s365 365 := h
  have b365 : s365.mem.read = s.mem.read := rfl
  generalize st365 : step i365 s365 = s369
  obtain ⟨pc365,l365,df365,m365,d365,r365⟩ := exec365 h365.live st365.symm
  have loc365 : s365.regs.get .r8 + 32 = addr (a.out+32) := by rw [gr8];exact (BitVec.ofNat_add (a.out) 32).symm
  rw [loc365] at d365
  have p365 := single ha h365 i365 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st365.symm
    (xs:=[rd (a.out+32) 8]) (by simp [accessOf,dataAccesses,operandAccess,i365,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc365)
  have h369 : Ready e a s369 369 := h365.move pc365 l365 df365 m365 .rax (by simp [sysvCalleeSaved])
    r365 (by rw [r365 _ (by decide)];exact h365.slot)
  have x365 : s369.regs.get .rax = addr (pos) := by exact d365.trans (readWord (s:=s365) (outSpan he (off:=32) (by decide) (by decide)).fit (show u64At s365.mem.read (a.out+32) = pos from by rw [b365];exact count))
  have b369 : s369.mem.read = s.mem.read := by rw [m365]
  generalize st369 : step i369 s369 = s373
  obtain ⟨pc369,l369,df369,m369,d369,r369⟩ := exec369 h369.live st369.symm
  have p369 := single ha h369 i369 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st369.symm (xs:=[]) rfl
  have h373 : Ready e a s373 373 := h369.move pc369 l369 df369 m369 .rax (by simp [sysvCalleeSaved])
    r369 (by rw [r369 _ (by decide)];exact h369.slot)
  have x369 : s373.regs.get .rax = addr (pos+1) := by rw [d369,x365];exact (BitVec.ofNat_add pos 1).symm
  have b373 : s373.mem.read = s.mem.read := by rw [m369];exact b369
  generalize st373 : step i373 s373 = s377
  obtain ⟨pc373,l373,df373,m373,r373⟩ := exec373 h373.live st373.symm
  have loc373 : s373.regs.get .r8 + 32 = addr (a.out+32) := by rw [r369 .r8 (by decide),r365 .r8 (by decide),gr8];exact (BitVec.ofNat_add (a.out) 32).symm
  rw [loc373] at m373
  have p373 := single ha h373 i373 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st373.symm
    (xs:=[wr (a.out+32) 8]) (by simp [accessOf,dataAccesses,operandAccess,i373,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc373)
  obtain ⟨fr373,data373,same373⟩ := publish (t:=s377) h373.frame (outSpan he (off:=32) (by decide) (by decide)).fit
    (outSpan he (off:=32) (by decide) (by decide)).wr (n:=pos+1) (by have := params a;omega) (by rw [m373,x369])
  have wr373 : Wrote s373.mem.read s377.mem.read (a.out+32) 8 (pos+1) := ⟨data373.2,same373⟩
  have h377 : Ready e a s377 377 := h373.store pc373 l373 df373 r373 fr373 rfl
  rw [b373] at wr373
  have b377 := wr373
  exact ⟨_,
    h377,
    ((p365.join p369).join p373),
    b377,
    (by rw [r373, r369 .rdi (by decide), r365 .rdi (by decide), grdi]),
    (by rw [r373, r369 .rdx (by decide), r365 .rdx (by decide), grdx]),
    (by rw [r373, r369 .r8 (by decide), r365 .r8 (by decide), gr8]),
    (by rw [r373, r369 .r9 (by decide), r365 .r9 (by decide), gr9])⟩

end Lantern.Proofs.X86_64.GetBuildersSweepWithdrawals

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

def epochLog (e : Env) (a : Args) : Log := [
    entry e 42 i42,
    entry e 45 i45,
    entry e 48 i48,
    entry e 52 (i52 a.preset),
    entry e 56 i56,
    entry e 59 i59]

def epochData (_e : Env) (a : Args) : List DataAccess := [
    rd (a.bitPtr) 8,
    rd (a.epochPtr) 8,
    rd (a.state+48) 8]


theorem runEpoch (ha : admitted e m a) (he : Entry m a)
    (read : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s.mem.read)
    (h : Ready e a s 42)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (a.bitPtr))
    (grdx : s.regs.get .rdx = addr (a.epochPtr))
    (_grcx : s.regs.get .rcx = addr (a.scratch))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (a.validators)) :
    ∃ t, Ready e a t (if a.epoch = current a then 92 else 61) ∧
      Segment e s t (epochLog e a) (epochData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rdx = addr (a.epoch) ∧
      t.regs.get .rcx = addr (a.bit) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (a.validators) ∧
      t.regs.get .rax = addr (current a) := by
  let s42 := s
  have h42 : Ready e a s42 42 := h
  have b42 : s42.mem.read = s.mem.read := rfl
  generalize st42 : step i42 s42 = s45
  obtain ⟨pc42,l42,df42,m42,d42,r42⟩ := exec42 h42.live st42.symm
  have loc42 : s42.regs.get .rsi = addr (a.bitPtr) := by rw [grsi]
  erw [loc42] at d42
  have p42 := single ha h42 i42 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st42.symm
    (xs:=[rd (a.bitPtr) 8]) (by simp [accessOf,dataAccesses,operandAccess,i42,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc42)
  have h45 : Ready e a s45 45 := h42.move pc42 l42 df42 m42 .rcx (by simp [sysvCalleeSaved])
    r42 (by rw [r42 _ (by decide)];exact h42.slot)
  have x42 : s45.regs.get .rcx = addr (a.bit) := by exact d42.trans (readWord (s:=s42) (bitSpan he).fit (show u64At s42.mem.read (a.bitPtr) = a.bit from by rw [b42];exact (read.read he (bitSpan he).toInput).trans he.flag))
  have b45 : s45.mem.read = s.mem.read := by rw [m42]
  generalize st45 : step i45 s45 = s48
  obtain ⟨pc45,l45,df45,m45,d45,r45⟩ := exec45 h45.live st45.symm
  have loc45 : s45.regs.get .rdx = addr (a.epochPtr) := by rw [r42 .rdx (by decide),grdx]
  erw [loc45] at d45
  have p45 := single ha h45 i45 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st45.symm
    (xs:=[rd (a.epochPtr) 8]) (by simp [accessOf,dataAccesses,operandAccess,i45,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc45)
  have h48 : Ready e a s48 48 := h45.move pc45 l45 df45 m45 .rdx (by simp [sysvCalleeSaved])
    r45 (by rw [r45 _ (by decide)];exact h45.slot)
  have x45 : s48.regs.get .rdx = addr (a.epoch) := by exact d45.trans (readWord (s:=s45) (epochSpan he).fit (show u64At s45.mem.read (a.epochPtr) = a.epoch from by rw [b45];exact (read.read he (epochSpan he).toInput).trans he.request))
  have b48 : s48.mem.read = s.mem.read := by rw [m45];exact b45
  generalize st48 : step i48 s48 = s52
  obtain ⟨pc48,l48,df48,m48,d48,r48⟩ := exec48 h48.live st48.symm
  have loc48 : s48.regs.get .rdi + 48 = addr (a.state+48) := by rw [r45 .rdi (by decide),r42 .rdi (by decide),grdi];exact (BitVec.ofNat_add (a.state) 48).symm
  erw [loc48] at d48
  have p48 := single ha h48 i48 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st48.symm
    (xs:=[rd (a.state+48) 8]) (by simp [accessOf,dataAccesses,operandAccess,i48,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc48)
  have h52 : Ready e a s52 52 := h48.move pc48 l48 df48 m48 .rax (by simp [sysvCalleeSaved])
    r48 (by rw [r48 _ (by decide)];exact h48.slot)
  have x48 : s52.regs.get .rax = addr (a.slot) := by exact d48.trans (readWord (s:=s48) (slotSpan he).fit (show u64At s48.mem.read (a.state+48) = a.slot from by rw [b48];exact (read.read he (slotSpan he).toInput).trans he.clock))
  have b52 : s52.mem.read = s.mem.read := by rw [m48];exact b48
  generalize st52 : step (i52 a.preset) s52 = s56
  obtain ⟨pc52,l52,df52,m52,d52,r52⟩ := exec52 a.preset h52.live st52.symm
  have p52 := single ha h52 (i52 a.preset) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st52.symm (xs:=[]) rfl
  have h56 : Ready e a s56 56 := h52.move pc52 l52 df52 m52 .rax (by simp [sysvCalleeSaved])
    r52 (by rw [r52 _ (by decide)];exact h52.slot)
  have x52 : s56.regs.get .rax = addr (current a) := by rw [d52,x48,clockShift he]
  have b56 : s56.mem.read = s.mem.read := by rw [m52];exact b52
  generalize st56 : step i56 s56 = s59
  obtain ⟨pc56,l56,df56,m56,cf56,zf56,r56⟩ := exec56 h56.live st56.symm
  have p56 := single ha h56 i56 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st56.symm (xs:=[]) rfl
  have h59 : Ready e a s59 59 := h56.store pc56 l56 df56 r56 (by unfold Frame;rw [m56];exact h56.frame) rfl
  have b59 : s59.mem.read = s.mem.read := by rw [m56];exact b56
  obtain ⟨s61,h61,p59,m59,r59⟩ := branch59 ha h59 (a.epoch = current a) (by
      simp only [Cc.eval,zf56];rw [r52 .rdx (by decide),r48 .rdx (by decide),x45,x52];exact wordEq he.epochLt (currentLt he))
  have b61 : s61.mem.read = s.mem.read := by rw [m59];exact b59
  exact ⟨_,
    h61,
    (((((p42.join p45).join p48).join p52).join p56).join p59),
    b61,
    (by rw [r59, r56, r52 .rdi (by decide), r48 .rdi (by decide), r45 .rdi (by decide), r42 .rdi (by decide), grdi]),
    (by rw [r59, r56, r52 .rdx (by decide), r48 .rdx (by decide), x45]),
    (by rw [r59, r56, r52 .rcx (by decide), r48 .rcx (by decide), r45 .rcx (by decide), x42]),
    (by rw [r59, r56, r52 .r8 (by decide), r48 .r8 (by decide), r45 .r8 (by decide), r42 .r8 (by decide), gr8]),
    (by rw [r59, r56, r52 .r9 (by decide), r48 .r9 (by decide), r45 .r9 (by decide), r42 .r9 (by decide), gr9]),
    (by rw [r59, r56, x52])⟩

end Lantern.Proofs.X86_64.GetUnslashedParticipatingIndices

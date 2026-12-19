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

def initLog (e : Env) (a : Args) : Log := [
    entry e 99 i99,
    entry e 102 (i102 a.preset),
    entry e 109 i109,
    entry e 112 i112]

def initData (_e : Env) (a : Args) : List DataAccess := [
    rd (field a) 8,
    wr (a.out+8) 8]


theorem runInit (ha : admitted e m a) (he : Entry m a)
    (read : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s.mem.read)
    (room : extent a ≤ a.room)
    (h : Ready e a s 99)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (a.epoch))
    (grcx : s.regs.get .rcx = addr (a.bit))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (a.validators))
    (grsi : s.regs.get .rsi = addr (selected a)) :
    ∃ t, Ready e a t 120 ∧
      Segment e s t (initLog e a) (initData e a) ∧
      Wrote s.mem.read t.mem.read (a.out+8) 8 (24) ∧
      t.regs.get .rdi = addr (source a 0) ∧
      t.regs.get .rsi = addr (atFlag a 0) ∧
      t.regs.get .rdx = addr (a.epoch) ∧
      t.regs.get .rcx = addr (a.bit) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (a.validators) := by
  let s99 := s
  have h99 : Ready e a s99 99 := h
  have b99 : s99.mem.read = s.mem.read := rfl
  generalize st99 : step i99 s99 = s102
  obtain ⟨pc99,l99,df99,m99,d99,r99⟩ := exec99 h99.live st99.symm
  have p99 := single ha h99 i99 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st99.symm (xs:=[]) rfl
  have h102 : Ready e a s102 102 := h99.move pc99 l99 df99 m99 .rsi (by simp [sysvCalleeSaved])
    r99 (by rw [r99 _ (by decide)];exact h99.slot)
  have x99 : s102.regs.get .rsi = addr (atFlag a 0) := by rw [d99,grdi,grsi,BitVec.add_comm];exact (BitVec.ofNat_add (a.state) (selected a)).symm
  have b102 : s102.mem.read = s.mem.read := by rw [m99]
  generalize st102 : step (i102 a.preset) s102 = s109
  obtain ⟨pc102,l102,df102,m102,d102,r102⟩ := exec102 a.preset h102.live st102.symm
  have loc102 : s102.regs.get .rdi + addr (validatorsOffset a.preset) = addr (field a) := by rw [r99 .rdi (by decide),grdi];exact (BitVec.ofNat_add _ _).symm
  erw [loc102] at d102
  have p102 := single ha h102 (i102 a.preset) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st102.symm
    (xs:=[rd (field a) 8]) (by generalize a.preset = pr at loc102 ⊢; cases pr <;> simp [accessOf,dataAccesses,operandAccess,i102,Ea.addr,Ea.offset,rd,wr,Size.bytes,flagsOffset,validatorsOffset,GetIndexForNewBuilder.slotsPerEpoch,GetIndexForNewBuilder.toEthLibPreset] at loc102 ⊢ <;> exact loc102)
  have h109 : Ready e a s109 109 := h102.move pc102 l102 df102 m102 .rax (by simp [sysvCalleeSaved])
    r102 (by rw [r102 _ (by decide)];exact h102.slot)
  have x102 : s109.regs.get .rax = addr (a.offset) := by exact d102.trans (readWord (s:=s102) (fieldSpan he (off:=0) (by decide) (by decide)).fit (show u64At s102.mem.read (field a) = a.offset from by rw [b102];exact (read.read he (fieldSpan he (off:=0) (by decide) (by decide)).toInput).trans he.off))
  have b109 : s109.mem.read = s.mem.read := by rw [m102];exact b102
  generalize st109 : step i109 s109 = s112
  obtain ⟨pc109,l109,df109,m109,d109,r109⟩ := exec109 h109.live st109.symm
  have p109 := single ha h109 i109 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st109.symm (xs:=[]) rfl
  have h112 : Ready e a s112 112 := h109.move pc109 l109 df109 m109 .rdi (by simp [sysvCalleeSaved])
    r109 (by rw [r109 _ (by decide)];exact h109.slot)
  have x109 : s112.regs.get .rdi = addr (source a 0) := by rw [d109,r102 .rdi (by decide),r99 .rdi (by decide),grdi,x102];exact (BitVec.ofNat_add (a.state) (a.offset)).symm
  have b112 : s112.mem.read = s.mem.read := by rw [m109];exact b109
  generalize st112 : step i112 s112 = s120
  obtain ⟨pc112,l112,df112,m112,r112⟩ := exec112 h112.live st112.symm
  have loc112 : s112.regs.get .r8 + 8 = addr (a.out+8) := by rw [r109 .r8 (by decide),r102 .r8 (by decide),r99 .r8 (by decide),gr8];exact (BitVec.ofNat_add (a.out) 8).symm
  erw [loc112] at m112
  have p112 := single ha h112 i112 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st112.symm
    (xs:=[wr (a.out+8) 8]) (by simp [accessOf,dataAccesses,operandAccess,i112,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc112)
  obtain ⟨fr112,data112,same112⟩ := publish (t:=s120) h112.frame (outSpan he room (off:=8) (by decide)).fit
    (outSpan he room (off:=8) (by decide)).wr (n:=24) (by decide) m112
  have wr112 : Wrote s112.mem.read s120.mem.read (a.out+8) 8 (24) := ⟨data112.2,same112⟩
  have h120 : Ready e a s120 120 := h112.store pc112 l112 df112 r112 fr112 rfl
  rw [b112] at wr112
  have b120 := wr112
  exact ⟨_,
    h120,
    (((p99.join p102).join p109).join p112),
    b120,
    (by rw [r112, x109]),
    (by rw [r112, r109 .rsi (by decide), r102 .rsi (by decide), x99]),
    (by rw [r112, r109 .rdx (by decide), r102 .rdx (by decide), r99 .rdx (by decide), grdx]),
    (by rw [r112, r109 .rcx (by decide), r102 .rcx (by decide), r99 .rcx (by decide), grcx]),
    (by rw [r112, r109 .r8 (by decide), r102 .r8 (by decide), r99 .r8 (by decide), gr8]),
    (by rw [r112, r109 .r9 (by decide), r102 .r9 (by decide), r99 .r9 (by decide), gr9])⟩

end Lantern.Proofs.X86_64.GetUnslashedParticipatingIndices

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

def prevLog (e : Env) (a : Args) : Log := [
    entry e 83 (i83 a.preset),
    entry e 90 i90]

def prevData (_e : Env) (a : Args) : List DataAccess := [
    rd (flagsField a) 8]


theorem runPrev (ha : admitted e m a) (he : Entry m a)
    (read : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s.mem.read)
    (h : Ready e a s 83)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (a.epoch))
    (grcx : s.regs.get .rcx = addr (a.bit))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (a.validators)) :
    ∃ t, Ready e a t 99 ∧
      Segment e s t (prevLog e a) (prevData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rdx = addr (a.epoch) ∧
      t.regs.get .rcx = addr (a.bit) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (a.validators) ∧
      t.regs.get .rsi = addr (a.prev) := by
  let s83 := s
  have h83 : Ready e a s83 83 := h
  have b83 : s83.mem.read = s.mem.read := rfl
  generalize st83 : step (i83 a.preset) s83 = s90
  obtain ⟨pc83,l83,df83,m83,d83,r83⟩ := exec83 a.preset h83.live st83.symm
  have loc83 : s83.regs.get .rdi + addr (flagsOffset a.preset) = addr (flagsField a) := by rw [grdi];exact (BitVec.ofNat_add _ _).symm
  erw [loc83] at d83
  have p83 := single ha h83 (i83 a.preset) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st83.symm
    (xs:=[rd (flagsField a) 8]) (by generalize a.preset = pr at loc83 ⊢; cases pr <;> simp [accessOf,dataAccesses,operandAccess,i83,Ea.addr,Ea.offset,rd,wr,Size.bytes,flagsOffset,validatorsOffset,GetIndexForNewBuilder.slotsPerEpoch,GetIndexForNewBuilder.toEthLibPreset] at loc83 ⊢ <;> exact loc83)
  have h90 : Ready e a s90 90 := h83.move pc83 l83 df83 m83 .rsi (by simp [sysvCalleeSaved])
    r83 (by rw [r83 _ (by decide)];exact h83.slot)
  have x83 : s90.regs.get .rsi = addr (a.prev) := by exact d83.trans (readWord (s:=s83) (flagsSpan he (off:=0) (by decide) (by decide)).fit (show u64At s83.mem.read (flagsField a) = a.prev from by rw [b83];exact (read.read he (flagsSpan he (off:=0) (by decide) (by decide)).toInput).trans he.prevRef))
  have b90 : s90.mem.read = s.mem.read := by rw [m83]
  obtain ⟨s92,h92,p90,m90,r90⟩ := back90 ha h90
  have b92 : s92.mem.read = s.mem.read := by rw [m90];exact b90
  exact ⟨_,
    h92,
    (p83.join p90),
    b92,
    (by rw [r90, r83 .rdi (by decide), grdi]),
    (by rw [r90, r83 .rdx (by decide), grdx]),
    (by rw [r90, r83 .rcx (by decide), grcx]),
    (by rw [r90, r83 .r8 (by decide), gr8]),
    (by rw [r90, r83 .r9 (by decide), gr9]),
    (by rw [r90, x83])⟩

end Lantern.Proofs.X86_64.GetUnslashedParticipatingIndices

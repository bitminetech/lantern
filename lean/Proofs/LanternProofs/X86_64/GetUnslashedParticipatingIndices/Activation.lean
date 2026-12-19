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

def activationLog (e : Env) (_a : Args) (_idx : Nat) : Log := [
    entry e 131 i131,
    entry e 135 i135,
    entry e 138 i138]

def activationData (_e : Env) (a : Args) (idx : Nat) : List DataAccess := [
    rd (source a idx+104) 8]


theorem runActivation (ha : admitted e m a) (he : Entry m a)
    (read : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s.mem.read)
    (hi : idx < a.validators)
    (h : Ready e a s 131)
    (grdi : s.regs.get .rdi = addr (source a idx))
    (grsi : s.regs.get .rsi = addr (atFlag a idx))
    (grdx : s.regs.get .rdx = addr (a.epoch))
    (grcx : s.regs.get .rcx = addr (a.bit))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (a.validators))
    (gr10 : s.regs.get .r10 = addr (idx))
    (gr11 : s.regs.get .r11 = addr (j)) :
    ∃ t, Ready e a t (if a.epoch < activation m a idx then 189 else 140) ∧
      Segment e s t (activationLog e a idx) (activationData e a idx) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (source a idx) ∧
      t.regs.get .rsi = addr (atFlag a idx) ∧
      t.regs.get .rdx = addr (a.epoch) ∧
      t.regs.get .rcx = addr (a.bit) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (a.validators) ∧
      t.regs.get .r10 = addr (idx) ∧
      t.regs.get .r11 = addr (j) := by
  let s131 := s
  have h131 : Ready e a s131 131 := h
  have b131 : s131.mem.read = s.mem.read := rfl
  generalize st131 : step i131 s131 = s135
  obtain ⟨pc131,l131,df131,m131,d131,r131⟩ := exec131 h131.live st131.symm
  have loc131 : s131.regs.get .rdi + 104 = addr (source a idx+104) := by rw [grdi];exact (BitVec.ofNat_add (source a idx) 104).symm
  erw [loc131] at d131
  have p131 := single ha h131 i131 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st131.symm
    (xs:=[rd (source a idx+104) 8]) (by simp [accessOf,dataAccesses,operandAccess,i131,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc131)
  have h135 : Ready e a s135 135 := h131.move pc131 l131 df131 m131 .rax (by simp [sysvCalleeSaved])
    r131 (by rw [r131 _ (by decide)];exact h131.slot)
  have x131 : s135.regs.get .rax = addr (activation m a idx) := by exact d131.trans (readWord (s:=s131) (itemAligned he hi (off:=104) (by decide) (by decide)).fit (show u64At s131.mem.read (source a idx+104) = activation m a idx from by rw [b131];exact (read.read he (itemAligned he hi (off:=104) (by decide) (by decide)).toInput).trans rfl))
  have b135 : s135.mem.read = s.mem.read := by rw [m131]
  generalize st135 : step i135 s135 = s138
  obtain ⟨pc135,l135,df135,m135,cf135,zf135,r135⟩ := exec135 h135.live st135.symm
  have p135 := single ha h135 i135 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st135.symm (xs:=[]) rfl
  have h138 : Ready e a s138 138 := h135.store pc135 l135 df135 r135 (by unfold Frame;rw [m135];exact h135.frame) rfl
  have b138 : s138.mem.read = s.mem.read := by rw [m135];exact b135
  obtain ⟨s140,h140,p138,m138,r138⟩ := branch138 ha h138 (a.epoch < activation m a idx) (by
      simp [Cc.eval,cf135];rw [r131 .rdx (by decide),grdx,x131,addrVal he.epochLt,addrVal (show activation m a idx < 2^64 from GetIndexForNewBuilder.u64At_lt _ _)])
  have b140 : s140.mem.read = s.mem.read := by rw [m138];exact b138
  exact ⟨_,
    h140,
    ((p131.join p135).join p138),
    b140,
    (by rw [r138, r135, r131 .rdi (by decide), grdi]),
    (by rw [r138, r135, r131 .rsi (by decide), grsi]),
    (by rw [r138, r135, r131 .rdx (by decide), grdx]),
    (by rw [r138, r135, r131 .rcx (by decide), grcx]),
    (by rw [r138, r135, r131 .r8 (by decide), gr8]),
    (by rw [r138, r135, r131 .r9 (by decide), gr9]),
    (by rw [r138, r135, r131 .r10 (by decide), gr10]),
    (by rw [r138, r135, r131 .r11 (by decide), gr11])⟩

end Lantern.Proofs.X86_64.GetUnslashedParticipatingIndices

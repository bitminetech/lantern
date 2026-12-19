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

def exitcheckLog (e : Env) (_a : Args) (_idx : Nat) : Log := [
    entry e 140 i140,
    entry e 144 i144,
    entry e 147 i147]

def exitcheckData (_e : Env) (a : Args) (idx : Nat) : List DataAccess := [
    rd (source a idx+112) 8]


theorem runExitCheck (ha : admitted e m a) (he : Entry m a)
    (read : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s.mem.read)
    (hi : idx < a.validators)
    (h : Ready e a s 140)
    (grdi : s.regs.get .rdi = addr (source a idx))
    (grsi : s.regs.get .rsi = addr (atFlag a idx))
    (grdx : s.regs.get .rdx = addr (a.epoch))
    (grcx : s.regs.get .rcx = addr (a.bit))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (a.validators))
    (gr10 : s.regs.get .r10 = addr (idx))
    (gr11 : s.regs.get .r11 = addr (j)) :
    ∃ t, Ready e a t (if exitAt m a idx ≤ a.epoch then 189 else 149) ∧
      Segment e s t (exitcheckLog e a idx) (exitcheckData e a idx) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (source a idx) ∧
      t.regs.get .rsi = addr (atFlag a idx) ∧
      t.regs.get .rdx = addr (a.epoch) ∧
      t.regs.get .rcx = addr (a.bit) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (a.validators) ∧
      t.regs.get .r10 = addr (idx) ∧
      t.regs.get .r11 = addr (j) := by
  let s140 := s
  have h140 : Ready e a s140 140 := h
  have b140 : s140.mem.read = s.mem.read := rfl
  generalize st140 : step i140 s140 = s144
  obtain ⟨pc140,l140,df140,m140,d140,r140⟩ := exec140 h140.live st140.symm
  have loc140 : s140.regs.get .rdi + 112 = addr (source a idx+112) := by rw [grdi];exact (BitVec.ofNat_add (source a idx) 112).symm
  erw [loc140] at d140
  have p140 := single ha h140 i140 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st140.symm
    (xs:=[rd (source a idx+112) 8]) (by simp [accessOf,dataAccesses,operandAccess,i140,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc140)
  have h144 : Ready e a s144 144 := h140.move pc140 l140 df140 m140 .rax (by simp [sysvCalleeSaved])
    r140 (by rw [r140 _ (by decide)];exact h140.slot)
  have x140 : s144.regs.get .rax = addr (exitAt m a idx) := by exact d140.trans (readWord (s:=s140) (itemAligned he hi (off:=112) (by decide) (by decide)).fit (show u64At s140.mem.read (source a idx+112) = exitAt m a idx from by rw [b140];exact (read.read he (itemAligned he hi (off:=112) (by decide) (by decide)).toInput).trans rfl))
  have b144 : s144.mem.read = s.mem.read := by rw [m140]
  generalize st144 : step i144 s144 = s147
  obtain ⟨pc144,l144,df144,m144,cf144,zf144,r144⟩ := exec144 h144.live st144.symm
  have p144 := single ha h144 i144 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st144.symm (xs:=[]) rfl
  have h147 : Ready e a s147 147 := h144.store pc144 l144 df144 r144 (by unfold Frame;rw [m144];exact h144.frame) rfl
  have b147 : s147.mem.read = s.mem.read := by rw [m144];exact b144
  obtain ⟨s149,h149,p147,m147,r147⟩ := branch147 ha h147 (exitAt m a idx ≤ a.epoch) (by
      simp [Cc.eval,cf144];rw [r140 .rdx (by decide),grdx,x140,addrVal he.epochLt,addrVal (show exitAt m a idx < 2^64 from GetIndexForNewBuilder.u64At_lt _ _)])
  have b149 : s149.mem.read = s.mem.read := by rw [m147];exact b147
  exact ⟨_,
    h149,
    ((p140.join p144).join p147),
    b149,
    (by rw [r147, r144, r140 .rdi (by decide), grdi]),
    (by rw [r147, r144, r140 .rsi (by decide), grsi]),
    (by rw [r147, r144, r140 .rdx (by decide), grdx]),
    (by rw [r147, r144, r140 .rcx (by decide), grcx]),
    (by rw [r147, r144, r140 .r8 (by decide), gr8]),
    (by rw [r147, r144, r140 .r9 (by decide), gr9]),
    (by rw [r147, r144, r140 .r10 (by decide), gr10]),
    (by rw [r147, r144, r140 .r11 (by decide), gr11])⟩

end Lantern.Proofs.X86_64.GetUnslashedParticipatingIndices

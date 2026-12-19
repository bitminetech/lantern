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

def scratchLog (e : Env) (_a : Args) : Log := [
    entry e 27 i27,
    entry e 33 i33,
    entry e 36 i36]

def scratchData (_e : Env) (a : Args) : List DataAccess := [
    rd (a.scratch) 8]


theorem runScratch (ha : admitted e m a) (he : Entry m a)
    (read : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s.mem.read)
    (h : Ready e a s 27)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (a.bitPtr))
    (grdx : s.regs.get .rdx = addr (a.epochPtr))
    (grcx : s.regs.get .rcx = addr (a.scratch))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (a.validators))
    (grax : s.regs.get .rax = addr (extent a)) :
    ∃ t, Ready e a t (if a.capacity < need a then 213 else 42) ∧
      Segment e s t (scratchLog e a) (scratchData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr (a.bitPtr) ∧
      t.regs.get .rdx = addr (a.epochPtr) ∧
      t.regs.get .rcx = addr (a.scratch) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (a.validators) := by
  let s27 := s
  have h27 : Ready e a s27 27 := h
  have b27 : s27.mem.read = s.mem.read := rfl
  generalize st27 : step i27 s27 = s33
  obtain ⟨pc27,l27,df27,m27,d27,r27⟩ := exec27 h27.live st27.symm
  have p27 := single ha h27 i27 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st27.symm (xs:=[]) rfl
  have h33 : Ready e a s33 33 := h27.move pc27 l27 df27 m27 .rax (by simp [sysvCalleeSaved])
    r27 (by rw [r27 _ (by decide)];exact h27.slot)
  have x27 : s33.regs.get .rax = addr (need a) := by rw [d27,grax];exact (BitVec.ofNat_add (extent a) 1048576).symm
  have b33 : s33.mem.read = s.mem.read := by rw [m27]
  generalize st33 : step i33 s33 = s36
  obtain ⟨pc33,l33,df33,m33,cf33,zf33,r33⟩ := exec33 h33.live st33.symm
  have loc33 : s33.regs.get .rcx = addr (a.scratch) := by rw [r27 .rcx (by decide),grcx]

  have p33 := single ha h33 i33 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st33.symm
    (xs:=[rd (a.scratch) 8]) (by simp [accessOf,dataAccesses,operandAccess,i33,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc33)
  have load33 := readWord (s:=s33) (scratchSpan he).fit (show u64At s33.mem.read (a.scratch) = a.capacity from by rw [b33];exact (read.read he (scratchSpan he).toInput).trans he.size)
  have h36 : Ready e a s36 36 := h33.store pc33 l33 df33 r33 (by unfold Frame;rw [m33];exact h33.frame) rfl
  have b36 : s36.mem.read = s.mem.read := by rw [m33];exact b33
  obtain ⟨s42,h42,p36,m36,r36⟩ := branch36 ha h36 (a.capacity < need a) (by
      simp only [Cc.eval,cf33,decide_eq_true_eq];rw [loc33,load33,x27,addrVal he.capacityLt,addrVal (sizeLt he)])
  have b42 : s42.mem.read = s.mem.read := by rw [m36];exact b36
  exact ⟨_,
    h42,
    ((p27.join p33).join p36),
    b42,
    (by rw [r36, r33, r27 .rdi (by decide), grdi]),
    (by rw [r36, r33, r27 .rsi (by decide), grsi]),
    (by rw [r36, r33, r27 .rdx (by decide), grdx]),
    (by rw [r36, r33, r27 .rcx (by decide), grcx]),
    (by rw [r36, r33, r27 .r8 (by decide), gr8]),
    (by rw [r36, r33, r27 .r9 (by decide), gr9])⟩

end Lantern.Proofs.X86_64.GetUnslashedParticipatingIndices

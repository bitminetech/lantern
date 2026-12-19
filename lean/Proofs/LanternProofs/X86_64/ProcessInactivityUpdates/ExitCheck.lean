import LanternProofs.InactivityArithmetic
import LanternProofs.InactivityFold
import LanternProofs.X86_64.ProcessInactivityUpdates.Branches

namespace Lantern.Proofs.X86_64.ProcessInactivityUpdates

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.ProcessInactivityUpdates
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.ProcessInactivityUpdates
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
open EthLib.Consensus (hasFlag)
def exitcheckLog (e : Env) (_a : Args) (_idx : Nat) : Log := [
    entry e 138 i138,
    entry e 142 i142,
    entry e 145 i145]

def exitcheckData (_e : Env) (a : Args) (idx : Nat) : List DataAccess := [
    rd (source a idx+112) 8]


theorem runExitCheck (ha : admitted e m a) (he : Entry m a)
    (read : Progress m a s.mem.read idx)
    (hi : idx < a.validators)
    (h : Ready e a s 138)
    (grdi : s.regs.get .rdi = addr (source a idx))
    (grsi : s.regs.get .rsi = addr (biasPtr a))
    (grdx : s.regs.get .rdx = addr (recovery a))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr8 : s.regs.get .r8 = addr (current a))
    (gr9 : s.regs.get .r9 = addr (atFlag a idx))
    (gr10 : s.regs.get .r10 = addr (dest a idx))
    (gr11 : s.regs.get .r11 = addr (a.validators - idx)) :
    ∃ t, Ready e a t (if exitAt a idx < current a then 182 else 147) ∧
      Segment e s t (exitcheckLog e a idx) (exitcheckData e a idx) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (source a idx) ∧
      t.regs.get .rsi = addr (biasPtr a) ∧
      t.regs.get .rdx = addr (recovery a) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .r8 = addr (current a) ∧
      t.regs.get .r9 = addr (atFlag a idx) ∧
      t.regs.get .r10 = addr (dest a idx) ∧
      t.regs.get .r11 = addr (a.validators - idx) := by
  let s138 := s
  have h138 : Ready e a s138 138 := h
  have b138 : s138.mem.read = s.mem.read := rfl
  generalize st138 : step i138 s138 = s142
  obtain ⟨pc138,l138,df138,m138,d138,r138⟩ := exec138 h138.live st138.symm
  have loc138 : s138.regs.get .rdi + 112 = addr (source a idx+112) := by rw [grdi];exact (BitVec.ofNat_add (source a idx) 112).symm
  erw [loc138] at d138
  have p138 := single ha h138 i138 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st138.symm
    (xs:=[rd (source a idx+112) 8]) (by simp [accessOf,dataAccesses,operandAccess,i138,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc138)
  have h142 : Ready e a s142 142 := h138.move pc138 l138 df138 m138 .rax (by simp [sysvCalleeSaved])
    r138 (by rw [r138 _ (by decide)];exact h138.slot)
  have x138 : s142.regs.get .rax = addr (exitAt a idx) := by exact d138.trans (readWord (s:=s138) (itemAligned he hi (off:=112) (by decide) (by decide)).fit (show u64At s138.mem.read (source a idx+112) = exitAt a idx from by rw [b138];exact (read.read (Nat.le_of_lt hi) (itemAligned he hi (off:=112) (by decide) (by decide)).toInput).trans (rowValues he hi).2.1))
  have b142 : s142.mem.read = s.mem.read := by rw [m138]
  generalize st142 : step i142 s142 = s145
  obtain ⟨pc142,l142,df142,m142,cf142,zf142,r142⟩ := exec142 h142.live st142.symm
  have p142 := single ha h142 i142 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st142.symm (xs:=[]) rfl
  have h145 : Ready e a s145 145 := h142.store pc142 l142 df142 r142 (by unfold Frame;rw [m142];exact h142.frame) rfl
  have b145 : s145.mem.read = s.mem.read := by rw [m142];exact b142
  obtain ⟨s147,h147,p145,m145,r145⟩ := branch145 ha h145 (exitAt a idx < current a) (by
      simp only [Cc.eval,cf142,decide_eq_true_eq];erw [x138,r138 .r8 (by decide),gr8,addrVal (show exitAt a idx < 2^64 by rw [← (rowValues he hi).2.1];exact GetIndexForNewBuilder.u64At_lt _ _),addrVal (currentLt a)])
  have b147 : s147.mem.read = s.mem.read := by rw [m145];exact b145
  exact ⟨_,
    h147,
    ((p138.join p142).join p145),
    b147,
    (by rw [r145, r142, r138 .rdi (by decide), grdi]),
    (by rw [r145, r142, r138 .rsi (by decide), grsi]),
    (by rw [r145, r142, r138 .rdx (by decide), grdx]),
    (by rw [r145, r142, r138 .rcx (by decide), grcx]),
    (by rw [r145, r142, r138 .r8 (by decide), gr8]),
    (by rw [r145, r142, r138 .r9 (by decide), gr9]),
    (by rw [r145, r142, r138 .r10 (by decide), gr10]),
    (by rw [r145, r142, r138 .r11 (by decide), gr11])⟩

end Lantern.Proofs.X86_64.ProcessInactivityUpdates

import LanternProofs.PayloadIndexArithmetic
import LanternProofs.X86_64.GetIndexedPayloadAttestation.CpuLemmas

namespace Lantern.Proofs.X86_64.GetIndexedPayloadAttestation

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetIndexedPayloadAttestation
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.GetIndexedPayloadAttestation
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.GetPtc (count width slotsPerEpoch)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {j : Nat}
def loadLog (e : Env) (a : Args) (_j : Nat) : Log := [
    entry e 108 i108,
    entry e 111 (i111 a.preset)]

def loadData (_e : Env) (a : Args) (j : Nat) : List DataAccess := [
    rd (maskAddr a j) 8]


theorem runLoad (ha : admitted e m a) (he : Entry m a)
    (read : Unchanged m a s.mem.read)
    (hj : j < groups a.preset)
    (h : Ready e a s 108)
    (grdi : s.regs.get .rdi = addr (seat a (pos a j 0)))
    (grsi : s.regs.get .rsi = addr (maskAddr a j))
    (grdx : s.regs.get .rdx = addr (cell a (selected a (pos a j 0)).length))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr10 : s.regs.get .r10 = addr (groups a.preset - j)) :
    ∃ t, Ready e a t 117 ∧
      Segment e s t (loadLog e a j) (loadData e a j) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (seat a (pos a j 0)) ∧
      t.regs.get .rsi = addr (maskAddr a j) ∧
      t.regs.get .rdx = addr (cell a (selected a (pos a j 0)).length) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .r10 = addr (groups a.preset - j) ∧
      t.regs.get .r8 = addr (a.masks j) ∧
      t.regs.get .r9 = addr (bits a.preset) := by
  let s108 := s
  have h108 : Ready e a s108 108 := h
  have b108 : s108.mem.read = s.mem.read := rfl
  generalize st108 : step i108 s108 = s111
  obtain ⟨pc108,l108,df108,m108,d108,r108⟩ := exec108 h108.live st108.symm
  have loc108 : s108.regs.get .rsi = addr (maskAddr a j) := by rw [grsi]
  erw [loc108] at d108
  have p108 := single ha h108 i108 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st108.symm
    (xs:=[rd (maskAddr a j) 8]) (by simp [accessOf,dataAccesses,operandAccess,i108,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc108)
  have h111 : Ready e a s111 111 := h108.move pc108 l108 df108 m108 .r8 (by simp [sysvCalleeSaved])
    r108 (by rw [r108 _ (by decide)];exact h108.slot)
  have x108 : s111.regs.get .r8 = addr (a.masks j) := by exact d108.trans (readWord (s:=s108) (maskSpan he hj).fit (show u64At s108.mem.read (maskAddr a j) = a.masks j from by rw [b108];exact read.readMask he hj))
  have b111 : s111.mem.read = s.mem.read := by rw [m108]
  generalize st111 : step (i111 a.preset) s111 = s117
  obtain ⟨pc111,l111,df111,m111,d111,r111⟩ := exec111 a.preset h111.live st111.symm
  have p111 := single ha h111 (i111 a.preset) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st111.symm (xs:=[]) rfl
  have h117 : Ready e a s117 117 := h111.move pc111 l111 df111 m111 .r9 (by simp [sysvCalleeSaved])
    r111 (by rw [r111 _ (by decide)];exact h111.slot)
  have x111 : s117.regs.get .r9 = addr (bits a.preset) := by rw [d111];generalize a.preset = pr;cases pr <;> rfl
  have b117 : s117.mem.read = s.mem.read := by rw [m111];exact b111
  exact ⟨_,
    h117,
    (p108.join p111),
    b117,
    (by rw [r111 .rdi (by decide), r108 .rdi (by decide), grdi]),
    (by rw [r111 .rsi (by decide), r108 .rsi (by decide), grsi]),
    (by rw [r111 .rdx (by decide), r108 .rdx (by decide), grdx]),
    (by rw [r111 .rcx (by decide), r108 .rcx (by decide), grcx]),
    (by rw [r111 .r10 (by decide), r108 .r10 (by decide), gr10]),
    (by rw [r111 .r8 (by decide), x108]),
    x111⟩

end Lantern.Proofs.X86_64.GetIndexedPayloadAttestation

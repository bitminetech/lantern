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
def invalidLog (e : Env) (_a : Args) : Log := [
    entry e 275 i275,
    entry e 282 i282]

def invalidData (_e : Env) (a : Args) : List DataAccess := [
    wr (a.out) 8]


theorem runInvalid (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a s 275)
    (grcx : s.regs.get .rcx = addr (a.out)) :
    ∃ t, Ready e a t 284 ∧
      Segment e s t (invalidLog e a) (invalidData e a) ∧
      Wrote s.mem.read t.mem.read (a.out) 8 (4) ∧
      t.regs.get .rax = addr (0) := by
  let s275 := s
  have h275 : Ready e a s275 275 := h
  have b275 : s275.mem.read = s.mem.read := rfl
  generalize st275 : step i275 s275 = s282
  obtain ⟨pc275,l275,df275,m275,r275⟩ := exec275 h275.live st275.symm
  have loc275 : s275.regs.get .rcx = addr (a.out) := by rw [grcx]
  erw [loc275] at m275
  have p275 := single ha h275 i275 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st275.symm
    (xs:=[wr (a.out) 8]) (by simp [accessOf,dataAccesses,operandAccess,i275,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc275)
  obtain ⟨fr275,data275,same275⟩ := publish (t:=s282) h275.frame (outSpan he).fit
    (outSpan he).wr (n:=4) (by decide) m275
  have wr275 : Wrote s275.mem.read s282.mem.read (a.out) 8 (4) := ⟨data275.2,same275⟩
  have h282 : Ready e a s282 282 := h275.store pc275 l275 df275 r275 fr275 rfl
  rw [b275] at wr275
  have b282 := wr275
  generalize st282 : step i282 s282 = s284
  obtain ⟨pc282,l282,df282,m282,d282,r282⟩ := exec282 h282.live st282.symm
  have p282 := single ha h282 i282 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st282.symm (xs:=[]) rfl
  have h284 : Ready e a s284 284 := h282.move pc282 l282 df282 m282 .rax (by simp [sysvCalleeSaved])
    r282 (by rw [r282 _ (by decide)];exact h282.slot)
  have x282 : s284.regs.get .rax = addr (0) := by exact d282
  have b284 : Wrote s.mem.read s284.mem.read (a.out) 8 (4) := by rw [m282];exact b282
  exact ⟨_,
    h284,
    (p275.join p282),
    b284,
    x282⟩

end Lantern.Proofs.X86_64.ProcessInactivityUpdates

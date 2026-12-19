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
def doneLog (e : Env) (_a : Args) : Log := [
    entry e 259 i259,
    entry e 266 i266]

def doneData (_e : Env) (a : Args) : List DataAccess := [
    wr (a.out) 8]


theorem runDone (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a s 259)
    (grcx : s.regs.get .rcx = addr (a.out)) :
    ∃ t, Ready e a t 268 ∧
      Segment e s t (doneLog e a) (doneData e a) ∧
      Wrote s.mem.read t.mem.read (a.out) 8 (0) ∧
      t.regs.get .rax = addr (0) := by
  let s259 := s
  have h259 : Ready e a s259 259 := h
  have b259 : s259.mem.read = s.mem.read := rfl
  generalize st259 : step i259 s259 = s266
  obtain ⟨pc259,l259,df259,m259,r259⟩ := exec259 h259.live st259.symm
  have loc259 : s259.regs.get .rcx = addr (a.out) := by rw [grcx]
  erw [loc259] at m259
  have p259 := single ha h259 i259 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st259.symm
    (xs:=[wr (a.out) 8]) (by simp [accessOf,dataAccesses,operandAccess,i259,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc259)
  obtain ⟨fr259,data259,same259⟩ := publish (t:=s266) h259.frame (outSpan he).fit
    (outSpan he).wr (n:=0) (by decide) m259
  have wr259 : Wrote s259.mem.read s266.mem.read (a.out) 8 (0) := ⟨data259.2,same259⟩
  have h266 : Ready e a s266 266 := h259.store pc259 l259 df259 r259 fr259 rfl
  rw [b259] at wr259
  have b266 := wr259
  generalize st266 : step i266 s266 = s268
  obtain ⟨pc266,l266,df266,m266,d266,r266⟩ := exec266 h266.live st266.symm
  have p266 := single ha h266 i266 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st266.symm (xs:=[]) rfl
  have h268 : Ready e a s268 268 := h266.move pc266 l266 df266 m266 .rax (by simp [sysvCalleeSaved])
    r266 (by rw [r266 _ (by decide)];exact h266.slot)
  have x266 : s268.regs.get .rax = addr (0) := by exact d266
  have b268 : Wrote s.mem.read s268.mem.read (a.out) 8 (0) := by rw [m266];exact b266
  exact ⟨_,
    h268,
    (p259.join p266),
    b268,
    x266⟩

end Lantern.Proofs.X86_64.ProcessInactivityUpdates

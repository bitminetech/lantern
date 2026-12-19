import LanternProofs.ConsolidationsArithmetic
import LanternProofs.ConsolidationsFold
import LanternProofs.X86_64.ProcessPendingConsolidations.Branches

namespace Lantern.Proofs.X86_64.ProcessPendingConsolidations

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.ProcessPendingConsolidations
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.ProcessPendingConsolidations
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)

variable {xs : Array UInt64}
variable {j : Nat}
def doneLog (e : Env) (_a : Args) : Log := [
    entry e 216 i216,
    entry e 223 i223]

def doneData (_e : Env) (a : Args) : List DataAccess := [
    wr (a.out) 8]


theorem runDone (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a s 216)
    (grcx : s.regs.get .rcx = addr (a.out)) :
    ∃ t, Ready e a t 225 ∧
      Segment e s t (doneLog e a) (doneData e a) ∧
      Wrote s.mem.read t.mem.read (a.out) 8 (0) ∧
      t.regs.get .rax = addr (0) := by
  let s216 := s
  have h216 : Ready e a s216 216 := h
  have b216 : s216.mem.read = s.mem.read := rfl
  generalize st216 : step i216 s216 = s223
  obtain ⟨pc216,l216,df216,m216,r216⟩ := exec216 h216.live st216.symm
  have loc216 : s216.regs.get .rcx = addr (a.out) := by rw [grcx]
  erw [loc216] at m216
  have p216 := single ha h216 i216 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st216.symm
    (xs:=[wr (a.out) 8]) (by simp [accessOf,dataAccesses,operandAccess,i216,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc216)
  obtain ⟨fr216,data216,same216⟩ := publish (t:=s223) h216.frame (outSpan he).fit
    (outSpan he).wr (n:=0) (by decide) m216
  have wr216 : Wrote s216.mem.read s223.mem.read (a.out) 8 (0) := ⟨data216.2,same216⟩
  have h223 : Ready e a s223 223 := h216.store pc216 l216 df216 r216 fr216 rfl
  rw [b216] at wr216
  have b223 := wr216
  generalize st223 : step i223 s223 = s225
  obtain ⟨pc223,l223,df223,m223,d223,r223⟩ := exec223 h223.live st223.symm
  have p223 := single ha h223 i223 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st223.symm (xs:=[]) rfl
  have h225 : Ready e a s225 225 := h223.move pc223 l223 df223 m223 .rax (by simp [sysvCalleeSaved])
    r223 (by rw [r223 _ (by decide)];exact h223.slot)
  have x223 : s225.regs.get .rax = addr (0) := by exact d223
  have b225 : Wrote s.mem.read s225.mem.read (a.out) 8 (0) := by rw [m223];exact b223
  exact ⟨_,
    h225,
    (p216.join p223),
    b225,
    x223⟩

end Lantern.Proofs.X86_64.ProcessPendingConsolidations

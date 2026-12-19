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
def invalidLog (e : Env) (_a : Args) : Log := [
    entry e 226 i226,
    entry e 233 i233]

def invalidData (_e : Env) (a : Args) : List DataAccess := [
    wr (a.out) 8]


theorem runInvalid (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a s 226)
    (grcx : s.regs.get .rcx = addr (a.out)) :
    ∃ t, Ready e a t 235 ∧
      Segment e s t (invalidLog e a) (invalidData e a) ∧
      Wrote s.mem.read t.mem.read (a.out) 8 (4) ∧
      t.regs.get .rax = addr (0) := by
  let s226 := s
  have h226 : Ready e a s226 226 := h
  have b226 : s226.mem.read = s.mem.read := rfl
  generalize st226 : step i226 s226 = s233
  obtain ⟨pc226,l226,df226,m226,r226⟩ := exec226 h226.live st226.symm
  have loc226 : s226.regs.get .rcx = addr (a.out) := by rw [grcx]
  erw [loc226] at m226
  have p226 := single ha h226 i226 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st226.symm
    (xs:=[wr (a.out) 8]) (by simp [accessOf,dataAccesses,operandAccess,i226,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc226)
  obtain ⟨fr226,data226,same226⟩ := publish (t:=s233) h226.frame (outSpan he).fit
    (outSpan he).wr (n:=4) (by decide) m226
  have wr226 : Wrote s226.mem.read s233.mem.read (a.out) 8 (4) := ⟨data226.2,same226⟩
  have h233 : Ready e a s233 233 := h226.store pc226 l226 df226 r226 fr226 rfl
  rw [b226] at wr226
  have b233 := wr226
  generalize st233 : step i233 s233 = s235
  obtain ⟨pc233,l233,df233,m233,d233,r233⟩ := exec233 h233.live st233.symm
  have p233 := single ha h233 i233 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st233.symm (xs:=[]) rfl
  have h235 : Ready e a s235 235 := h233.move pc233 l233 df233 m233 .rax (by simp [sysvCalleeSaved])
    r233 (by rw [r233 _ (by decide)];exact h233.slot)
  have x233 : s235.regs.get .rax = addr (0) := by exact d233
  have b235 : Wrote s.mem.read s235.mem.read (a.out) 8 (4) := by rw [m233];exact b233
  exact ⟨_,
    h235,
    (p226.join p233),
    b235,
    x233⟩

end Lantern.Proofs.X86_64.ProcessPendingConsolidations

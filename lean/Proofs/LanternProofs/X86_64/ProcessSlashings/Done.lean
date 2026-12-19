import LanternProofs.SlashingPenaltyAgreement
import LanternProofs.X86_64.ProcessSlashings.CpuLemmas

namespace Lantern.Proofs.X86_64.ProcessSlashings

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.ProcessSlashings
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.ProcessSlashings
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {acc : Nat} {xs : Array UInt64}
def doneLog (e : Env) (_a : Args) : Log := [
    entry e 426 i426,
    entry e 428 i428]

def doneData (_e : Env) (a : Args) : List DataAccess := [
    wr (a.out) 8]


theorem runDone (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a s 426)
    (grcx : s.regs.get .rcx = addr (a.out)) :
    ∃ t, Ready e a t 431 ∧
      Segment e s t (doneLog e a) (doneData e a) ∧
      Wrote s.mem.read t.mem.read (a.out) 8 (0) ∧
      t.regs.get .rax = addr (0) := by
  let s426 := s
  have h426 : Ready e a s426 426 := h
  have b426 : s426.mem.read = s.mem.read := rfl
  generalize st426 : step i426 s426 = s428
  obtain ⟨pc426,l426,df426,m426,d426,r426⟩ := exec426 h426.live st426.symm
  have p426 := single ha h426 i426 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st426.symm (xs:=[]) rfl
  have h428 : Ready e a s428 428 := h426.move pc426 l426 df426 m426 .rax (by simp [sysvCalleeSaved])
    r426 (by rw [r426 _ (by decide)];exact h426.slot)
  have x426 : s428.regs.get .rax = addr (0) := by exact d426
  have b428 : s428.mem.read = s.mem.read := by rw [m426]
  generalize st428 : step i428 s428 = s431
  obtain ⟨pc428,l428,df428,m428,r428⟩ := exec428 h428.live st428.symm
  have loc428 : s428.regs.get .rcx = addr (a.out) := by rw [r426 .rcx (by decide),grcx]
  erw [loc428] at m428
  have p428 := single ha h428 i428 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st428.symm
    (xs:=[wr (a.out) 8]) (by simp [accessOf,dataAccesses,operandAccess,i428,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc428)
  obtain ⟨fr428,data428,same428⟩ := publish (t:=s431) h428.frame (outSpan he).fit
    (outSpan he).wr (n:=0) (by decide) (by rw [m428,x426])
  have wr428 : Wrote s428.mem.read s431.mem.read (a.out) 8 (0) := ⟨data428.2,same428⟩
  have h431 : Ready e a s431 431 := h428.store pc428 l428 df428 r428 fr428 rfl
  rw [b428] at wr428
  have b431 := wr428
  exact ⟨_,
    h431,
    (p426.join p428),
    b431,
    (by rw [r428, x426])⟩

end Lantern.Proofs.X86_64.ProcessSlashings

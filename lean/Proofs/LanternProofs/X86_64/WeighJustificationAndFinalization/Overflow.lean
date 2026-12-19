import LanternProofs.JustificationSpans
import LanternProofs.X86_64.WeighJustificationAndFinalization.CpuLemmas

namespace Lantern.Proofs.X86_64.WeighJustificationAndFinalization

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.WeighJustificationAndFinalization
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.WeighJustificationAndFinalization
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {src : Nat}

def overflowLog (e : Env) (_a : Args) : Log := [
    entry e 558 i558,
    entry e 565 i565,
    entry e 568 i568]

def overflowData (_e : Env) (a : Args) : List DataAccess := [
    wr (a.out) 8]


theorem runOverflow (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a s 558)
    (gr8 : s.regs.get .r8 = addr (a.out)) :
    ∃ t, Ready e a t 575 ∧
      Segment e s t (overflowLog e a) (overflowData e a) ∧
      Wrote s.mem.read t.mem.read (a.out) 8 (4) ∧
      t.regs.get .rax = addr (0) := by
  let s558 := s
  have h558 : Ready e a s558 558 := h
  have b558 : s558.mem.read = s.mem.read := rfl
  generalize st558 : step i558 s558 = s565
  obtain ⟨pc558,l558,df558,m558,d558,r558⟩ := exec558 h558.live st558.symm
  have p558 := single ha h558 i558 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st558.symm (xs:=[]) rfl
  have h565 : Ready e a s565 565 := h558.move pc558 l558 df558 m558 .rax (by simp [sysvCalleeSaved])
    r558 (by rw [r558 _ (by decide)];exact h558.slot)
  have x558 : s565.regs.get .rax = addr (4) := by exact d558
  have b565 : s565.mem.read = s.mem.read := by rw [m558]
  generalize st565 : step i565 s565 = s568
  obtain ⟨pc565,l565,df565,m565,r565⟩ := exec565 h565.live st565.symm
  have loc565 : s565.regs.get .r8 = addr (a.out) := by rw [r558 .r8 (by decide),gr8]
  erw [loc565] at m565
  have p565 := single ha h565 i565 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st565.symm
    (xs:=[wr (a.out) 8]) (by simp [accessOf,dataAccesses,operandAccess,i565,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc565)
  obtain ⟨fr565,data565,same565⟩ := publish (t:=s568) h565.frame (outSpan he).fit
    (outSpan he).wr (n:=4) (by decide) (by rw [m565,x558])
  have wr565 : Wrote s565.mem.read s568.mem.read (a.out) 8 (4) := ⟨data565.2,same565⟩
  have h568 : Ready e a s568 568 := h565.store pc565 l565 df565 r565 fr565 rfl
  rw [b565] at wr565
  have b568 := wr565
  generalize st568 : step i568 s568 = s575
  obtain ⟨pc568,l568,df568,m568,d568,r568⟩ := exec568 h568.live st568.symm
  have p568 := single ha h568 i568 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st568.symm (xs:=[]) rfl
  have h575 : Ready e a s575 575 := h568.move pc568 l568 df568 m568 .rax (by simp [sysvCalleeSaved])
    r568 (by rw [r568 _ (by decide)];exact h568.slot)
  have x568 : s575.regs.get .rax = addr (0) := by exact d568
  have b575 : Wrote s.mem.read s575.mem.read (a.out) 8 (4) := by rw [m568];exact b568
  exact ⟨_,
    h575,
    ((p558.join p565).join p568),
    b575,
    x568⟩

end Lantern.Proofs.X86_64.WeighJustificationAndFinalization

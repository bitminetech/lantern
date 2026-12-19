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

def sloterrorLog (e : Env) (_a : Args) : Log := [
    entry e 540 i540,
    entry e 547 i547,
    entry e 550 i550]

def sloterrorData (_e : Env) (a : Args) : List DataAccess := [
    wr (a.out) 8]


theorem runSlotError (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a s 540)
    (gr8 : s.regs.get .r8 = addr (a.out)) :
    ∃ t, Ready e a t 557 ∧
      Segment e s t (sloterrorLog e a) (sloterrorData e a) ∧
      Wrote s.mem.read t.mem.read (a.out) 8 (2) ∧
      t.regs.get .rax = addr (0) := by
  let s540 := s
  have h540 : Ready e a s540 540 := h
  have b540 : s540.mem.read = s.mem.read := rfl
  generalize st540 : step i540 s540 = s547
  obtain ⟨pc540,l540,df540,m540,d540,r540⟩ := exec540 h540.live st540.symm
  have p540 := single ha h540 i540 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st540.symm (xs:=[]) rfl
  have h547 : Ready e a s547 547 := h540.move pc540 l540 df540 m540 .rax (by simp [sysvCalleeSaved])
    r540 (by rw [r540 _ (by decide)];exact h540.slot)
  have x540 : s547.regs.get .rax = addr (2) := by exact d540
  have b547 : s547.mem.read = s.mem.read := by rw [m540]
  generalize st547 : step i547 s547 = s550
  obtain ⟨pc547,l547,df547,m547,r547⟩ := exec547 h547.live st547.symm
  have loc547 : s547.regs.get .r8 = addr (a.out) := by rw [r540 .r8 (by decide),gr8]
  erw [loc547] at m547
  have p547 := single ha h547 i547 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st547.symm
    (xs:=[wr (a.out) 8]) (by simp [accessOf,dataAccesses,operandAccess,i547,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc547)
  obtain ⟨fr547,data547,same547⟩ := publish (t:=s550) h547.frame (outSpan he).fit
    (outSpan he).wr (n:=2) (by decide) (by rw [m547,x540])
  have wr547 : Wrote s547.mem.read s550.mem.read (a.out) 8 (2) := ⟨data547.2,same547⟩
  have h550 : Ready e a s550 550 := h547.store pc547 l547 df547 r547 fr547 rfl
  rw [b547] at wr547
  have b550 := wr547
  generalize st550 : step i550 s550 = s557
  obtain ⟨pc550,l550,df550,m550,d550,r550⟩ := exec550 h550.live st550.symm
  have p550 := single ha h550 i550 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st550.symm (xs:=[]) rfl
  have h557 : Ready e a s557 557 := h550.move pc550 l550 df550 m550 .rax (by simp [sysvCalleeSaved])
    r550 (by rw [r550 _ (by decide)];exact h550.slot)
  have x550 : s557.regs.get .rax = addr (0) := by exact d550
  have b557 : Wrote s.mem.read s557.mem.read (a.out) 8 (2) := by rw [m550];exact b550
  exact ⟨_,
    h557,
    ((p540.join p547).join p550),
    b557,
    x550⟩

end Lantern.Proofs.X86_64.WeighJustificationAndFinalization

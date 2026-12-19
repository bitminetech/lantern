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

def doneLog (e : Env) (_a : Args) : Log := [
    entry e 522 i522,
    entry e 529 i529,
    entry e 532 i532]

def doneData (_e : Env) (a : Args) : List DataAccess := [
    wr (a.out) 8]


theorem runDone (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a s 522)
    (gr8 : s.regs.get .r8 = addr (a.out)) :
    ∃ t, Ready e a t 539 ∧
      Segment e s t (doneLog e a) (doneData e a) ∧
      Wrote s.mem.read t.mem.read (a.out) 8 (0) ∧
      t.regs.get .rax = addr (0) := by
  let s522 := s
  have h522 : Ready e a s522 522 := h
  have b522 : s522.mem.read = s.mem.read := rfl
  generalize st522 : step i522 s522 = s529
  obtain ⟨pc522,l522,df522,m522,d522,r522⟩ := exec522 h522.live st522.symm
  have p522 := single ha h522 i522 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st522.symm (xs:=[]) rfl
  have h529 : Ready e a s529 529 := h522.move pc522 l522 df522 m522 .rax (by simp [sysvCalleeSaved])
    r522 (by rw [r522 _ (by decide)];exact h522.slot)
  have x522 : s529.regs.get .rax = addr (0) := by exact d522
  have b529 : s529.mem.read = s.mem.read := by rw [m522]
  generalize st529 : step i529 s529 = s532
  obtain ⟨pc529,l529,df529,m529,r529⟩ := exec529 h529.live st529.symm
  have loc529 : s529.regs.get .r8 = addr (a.out) := by rw [r522 .r8 (by decide),gr8]
  erw [loc529] at m529
  have p529 := single ha h529 i529 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st529.symm
    (xs:=[wr (a.out) 8]) (by simp [accessOf,dataAccesses,operandAccess,i529,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc529)
  obtain ⟨fr529,data529,same529⟩ := publish (t:=s532) h529.frame (outSpan he).fit
    (outSpan he).wr (n:=0) (by decide) (by rw [m529,x522])
  have wr529 : Wrote s529.mem.read s532.mem.read (a.out) 8 (0) := ⟨data529.2,same529⟩
  have h532 : Ready e a s532 532 := h529.store pc529 l529 df529 r529 fr529 rfl
  rw [b529] at wr529
  have b532 := wr529
  generalize st532 : step i532 s532 = s539
  obtain ⟨pc532,l532,df532,m532,d532,r532⟩ := exec532 h532.live st532.symm
  have p532 := single ha h532 i532 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st532.symm (xs:=[]) rfl
  have h539 : Ready e a s539 539 := h532.move pc532 l532 df532 m532 .rax (by simp [sysvCalleeSaved])
    r532 (by rw [r532 _ (by decide)];exact h532.slot)
  have x532 : s539.regs.get .rax = addr (0) := by exact d532
  have b539 : Wrote s.mem.read s539.mem.read (a.out) 8 (0) := by rw [m532];exact b532
  exact ⟨_,
    h539,
    ((p522.join p529).join p532),
    b539,
    x532⟩

end Lantern.Proofs.X86_64.WeighJustificationAndFinalization

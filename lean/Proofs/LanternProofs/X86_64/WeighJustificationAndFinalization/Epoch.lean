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

def epochLog (e : Env) (_a : Args) : Log := [
    entry e 452 i452,
    entry e 456 i456]

def epochData (_e : Env) (a : Args) : List DataAccess := [
    wr (cell a 6) 8]


theorem runEpoch (ha : admitted e m a) (he : Entry m a)
    (_ok : pick a ≠ 0)
    (h : Ready e a s 452)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (pick a))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr11 : s.regs.get .r11 = addr (header a)) :
    ∃ t, Ready e a t 460 ∧
      Segment e s t (epochLog e a) (epochData e a) ∧
      Wrote s.mem.read t.mem.read (cell a 6) 8 (chosen a) ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rdx = addr (chosen a) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r11 = addr (header a) := by
  let s452 := s
  have h452 : Ready e a s452 452 := h
  have b452 : s452.mem.read = s.mem.read := rfl
  generalize st452 : step i452 s452 = s456
  obtain ⟨pc452,l452,df452,m452,d452,r452⟩ := exec452 h452.live st452.symm
  have p452 := single ha h452 i452 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st452.symm (xs:=[]) rfl
  have h456 : Ready e a s456 456 := h452.move pc452 l452 df452 m452 .rdx (by simp [sysvCalleeSaved])
    r452 (by rw [r452 _ (by decide)];exact h452.slot)
  have x452 : s456.regs.get .rdx = addr (chosen a) := by rw [d452,grdx];exact addrDiff (by omega : 1 ≤ pick a)
  have b456 : s456.mem.read = s.mem.read := by rw [m452]
  generalize st456 : step i456 s456 = s460
  obtain ⟨pc456,l456,df456,m456,r456⟩ := exec456 h456.live st456.symm
  have loc456 : s456.regs.get .r11 + 48 = addr (cell a 6) := by rw [r452 .r11 (by decide),gr11];apply plusAddr (y:=48);unfold cell;omega
  erw [loc456] at m456
  have p456 := single ha h456 i456 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st456.symm
    (xs:=[wr (cell a 6) 8]) (by simp [accessOf,dataAccesses,operandAccess,i456,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc456)
  obtain ⟨fr456,data456,same456⟩ := publish (t:=s460) h456.frame (cellSpan he 6 (by decide)).fit
    (cellSpan he 6 (by decide)).wr (n:=chosen a) (chosenLt a) (by rw [m456,x452])
  have wr456 : Wrote s456.mem.read s460.mem.read (cell a 6) 8 (chosen a) := ⟨data456.2,same456⟩
  have h460 : Ready e a s460 460 := h456.store pc456 l456 df456 r456 fr456 rfl
  rw [b456] at wr456
  have b460 := wr456
  exact ⟨_,
    h460,
    (p452.join p456),
    b460,
    (by rw [r456, r452 .rdi (by decide), grdi]),
    (by rw [r456, x452]),
    (by rw [r456, r452 .r8 (by decide), gr8]),
    (by rw [r456, r452 .r11 (by decide), gr11])⟩

end Lantern.Proofs.X86_64.WeighJustificationAndFinalization

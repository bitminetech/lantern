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

def newLog (e : Env) (_a : Args) : Log := [
    entry e 446 i446,
    entry e 450 i450]

def newData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runNew (ha : admitted e m a) (_he : Entry m a)
    (h : Ready e a s 446)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (pick a))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr11 : s.regs.get .r11 = addr (header a)) :
    ∃ t, Ready e a t (if pick a = 0 then 522 else 452) ∧
      Segment e s t (newLog e a) (newData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rdx = addr (pick a) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r11 = addr (header a) := by
  let s446 := s
  have h446 : Ready e a s446 446 := h
  have b446 : s446.mem.read = s.mem.read := rfl
  generalize st446 : step i446 s446 = s450
  obtain ⟨pc446,l446,df446,m446,cf446,zf446,r446⟩ := exec446 h446.live st446.symm
  have p446 := single ha h446 i446 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st446.symm (xs:=[]) rfl
  have h450 : Ready e a s450 450 := h446.store pc446 l446 df446 r446 (by unfold Frame;rw [m446];exact h446.frame) rfl
  have b450 : s450.mem.read = s.mem.read := by rw [m446]
  obtain ⟨s452,h452,p450,m450,r450⟩ := branch450 ha h450 (pick a = 0) (by
      simp only [Cc.eval,zf446];rw [grdx];exact wordEq (pickLt a) (show 0 < 2^64 by decide))
  have b452 : s452.mem.read = s.mem.read := by rw [m450];exact b450
  exact ⟨_,
    h452,
    (p446.join p450),
    b452,
    (by rw [r450, r446, grdi]),
    (by rw [r450, r446, grdx]),
    (by rw [r450, r446, gr8]),
    (by rw [r450, r446, gr11])⟩

end Lantern.Proofs.X86_64.WeighJustificationAndFinalization

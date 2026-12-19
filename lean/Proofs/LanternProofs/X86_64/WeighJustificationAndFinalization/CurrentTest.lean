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

def currenttestLog (e : Env) (_a : Args) : Log := [
    entry e 150 i150,
    entry e 153 i153]

def currenttestData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runCurrentTest (ha : admitted e m a) (_he : Entry m a)
    (ok : (a.right.toNat+a.right.toNat)+a.right.toNat < 2^64 ∧ (a.total.toNat+a.total.toNat) < 2^64)
    (h : Ready e a s 150)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr ((a.total.toNat+a.total.toNat)))
    (grdx : s.regs.get .rdx = addr (prevPick a))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (current a))
    (gr10 : s.regs.get .r10 = addr (before a))
    (gr11 : s.regs.get .r11 = addr (header a))
    (grax : s.regs.get .rax = addr ((a.right.toNat+a.right.toNat)+a.right.toNat)) :
    ∃ t, Ready e a t (if (a.right.toNat+a.right.toNat)+a.right.toNat < (a.total.toNat+a.total.toNat) then 195 else 155) ∧
      Segment e s t (currenttestLog e a) (currenttestData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rdx = addr (prevPick a) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (current a) ∧
      t.regs.get .r10 = addr (before a) ∧
      t.regs.get .r11 = addr (header a) := by
  let s150 := s
  have h150 : Ready e a s150 150 := h
  have b150 : s150.mem.read = s.mem.read := rfl
  generalize st150 : step i150 s150 = s153
  obtain ⟨pc150,l150,df150,m150,cf150,zf150,r150⟩ := exec150 h150.live st150.symm
  have p150 := single ha h150 i150 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st150.symm (xs:=[]) rfl
  have h153 : Ready e a s153 153 := h150.store pc150 l150 df150 r150 (by unfold Frame;rw [m150];exact h150.frame) rfl
  have b153 : s153.mem.read = s.mem.read := by rw [m150]
  obtain ⟨s155,h155,p153,m153,r153⟩ := branch153 ha h153 ((a.right.toNat+a.right.toNat)+a.right.toNat < (a.total.toNat+a.total.toNat)) (by
      simp only [Cc.eval,cf150,decide_eq_true_eq];erw [grax,grsi,addrVal ok.1,addrVal ok.2])
  have b155 : s155.mem.read = s.mem.read := by rw [m153];exact b153
  exact ⟨_,
    h155,
    (p150.join p153),
    b155,
    (by rw [r153, r150, grdi]),
    (by rw [r153, r150, grdx]),
    (by rw [r153, r150, gr8]),
    (by rw [r153, r150, gr9]),
    (by rw [r153, r150, gr10]),
    (by rw [r153, r150, gr11])⟩

end Lantern.Proofs.X86_64.WeighJustificationAndFinalization

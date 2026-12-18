import LanternProofs.OnTickCalc
import LanternProofs.X86_64.OnTick.Basic

namespace Lantern.Proofs.X86_64.OnTick

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.OnTick
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.OnTick
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}



open Lantern.Reference.OnTickPerSlot (slotsPerEpoch)
open Lantern.Reference.ForkDataRoot (Wrote)
def beforeLog (e : Env) (_a : Args) := [entry e 27 i27, entry e 30 i30]
def beforeData (_e : Env) (_a : Args) : List DataAccess := []

theorem runBefore (ha : admitted e m a) (_he : Entry m a) (w : Words)
    (h : Ready e a s 27) (bank : Bank m a s.mem.read (w))
    (grdi : s.regs.get .rdi = addr a.store)
    (grdx : s.regs.get .rdx = addr a.verdict)
    (gr8 : s.regs.get .r8 = addr (w 53))
    (grcx : s.regs.get .rcx = addr (w 2))
    (grax : s.regs.get .rax = addr (w 1))
    (gr10 : s.regs.get .r10 = addr (w 52)) :
    ∃ t, Ready e a t (if w 1 < w 2 then 257 else 36) ∧
      Segment e s t (beforeLog e a) (beforeData e a) ∧
      Bank m a t.mem.read (w) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr a.store ∧
      t.regs.get .rdx = addr a.verdict ∧
      t.regs.get .r8 = addr (w 53) ∧
      t.regs.get .rcx = addr (w 2) ∧
      t.regs.get .rax = addr (w 1) ∧
      t.regs.get .r10 = addr (w 52) := by
  let s27 := s
  have h27 : Ready e a s27 27 := h
  have b27 : Bank m a s27.mem.read (w) := bank
  generalize st27 : step i27 s27 = s30
  obtain ⟨pc27,l27,df27,m27,cf27,r27⟩ := exec27 h27.live st27.symm
  have p27 := single ha h27 i27 rfl (by first | decide | exact of_decide_eq_true rfl) (by first | decide | exact of_decide_eq_true rfl) st27.symm (xs:=[]) rfl
  have h30 : Ready e a s30 30 := h27.store pc27 l27 df27 r27 (by unfold Frame;rw [m27];exact h27.frame) rfl
  have b30 : Bank m a s30.mem.read (w) := by rw [m27]; exact b27
  obtain ⟨s36,h36,p30,m30,r30⟩ := branch30 ha h30 (w 1 < w 2)
    (by simp only [Cc.eval,cf27,grax,grcx,s27,val (bound (i:=1) bank (by decide)),val (bound (i:=2) bank (by decide)),Bool.not_eq_true',
      decide_eq_true_eq,decide_eq_false_iff_not,Nat.not_lt])
  have b36 : Bank m a s36.mem.read (w) := by rw [m30]; exact b30
  exact ⟨_,
    h36,
    (p27.join p30),
    b36,
    by rw [m30,m27],
    (by rw [r30, r27, grdi]),
    (by rw [r30, r27, grdx]),
    (by rw [r30, r27, gr8]),
    (by rw [r30, r27, grcx]),
    (by rw [r30, r27, grax]),
    (by rw [r30, r27, gr10])⟩

end Lantern.Proofs.X86_64.OnTick

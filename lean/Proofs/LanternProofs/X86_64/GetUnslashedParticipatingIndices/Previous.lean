import LanternProofs.ParticipationMatching
import LanternProofs.GetUnslashedParticipatingIndices
import LanternProofs.X86_64.GetUnslashedParticipatingIndices.Branches

namespace Lantern.Proofs.X86_64.GetUnslashedParticipatingIndices

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetUnslashedParticipatingIndices
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.GetUnslashedParticipatingIndices
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {j : Nat}

def previousLog (e : Env) (_a : Args) : Log := [
    entry e 70 i70,
    entry e 74 i74,
    entry e 77 i77]

def previousData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runPrevious (ha : admitted e m a) (he : Entry m a)
    (nz : current a ≠ 0)
    (h : Ready e a s 70)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (a.epoch))
    (grcx : s.regs.get .rcx = addr (a.bit))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (a.validators))
    (grax : s.regs.get .rax = addr (current a)) :
    ∃ t, Ready e a t (if a.epoch ≠ current a-1 then 219 else 83) ∧
      Segment e s t (previousLog e a) (previousData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rdx = addr (a.epoch) ∧
      t.regs.get .rcx = addr (a.bit) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (a.validators) := by
  let s70 := s
  have h70 : Ready e a s70 70 := h
  have b70 : s70.mem.read = s.mem.read := rfl
  generalize st70 : step i70 s70 = s74
  obtain ⟨pc70,l70,df70,m70,d70,r70⟩ := exec70 h70.live st70.symm
  have p70 := single ha h70 i70 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st70.symm (xs:=[]) rfl
  have h74 : Ready e a s74 74 := h70.move pc70 l70 df70 m70 .rax (by simp [sysvCalleeSaved])
    r70 (by rw [r70 _ (by decide)];exact h70.slot)
  have x70 : s74.regs.get .rax = addr (current a-1) := by rw [d70,grax,subOne nz]
  have b74 : s74.mem.read = s.mem.read := by rw [m70]
  generalize st74 : step i74 s74 = s77
  obtain ⟨pc74,l74,df74,m74,cf74,zf74,r74⟩ := exec74 h74.live st74.symm
  have p74 := single ha h74 i74 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st74.symm (xs:=[]) rfl
  have h77 : Ready e a s77 77 := h74.store pc74 l74 df74 r74 (by unfold Frame;rw [m74];exact h74.frame) rfl
  have b77 : s77.mem.read = s.mem.read := by rw [m74];exact b74
  obtain ⟨s83,h83,p77,m77,r77⟩ := branch77 ha h77 (a.epoch ≠ current a-1) (by
      simp only [Cc.eval,zf74];rw [r70 .rdx (by decide),grdx,x70];exact notEq he.epochLt (show current a-1 < 2^64 by have := currentLt he;omega))
  have b83 : s83.mem.read = s.mem.read := by rw [m77];exact b77
  exact ⟨_,
    h83,
    ((p70.join p74).join p77),
    b83,
    (by rw [r77, r74, r70 .rdi (by decide), grdi]),
    (by rw [r77, r74, r70 .rdx (by decide), grdx]),
    (by rw [r77, r74, r70 .rcx (by decide), grcx]),
    (by rw [r77, r74, r70 .r8 (by decide), gr8]),
    (by rw [r77, r74, r70 .r9 (by decide), gr9])⟩

end Lantern.Proofs.X86_64.GetUnslashedParticipatingIndices

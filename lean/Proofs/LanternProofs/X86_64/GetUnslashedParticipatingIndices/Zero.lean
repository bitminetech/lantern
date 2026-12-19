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

def zeroLog (e : Env) (_a : Args) : Log := [
    entry e 61 i61,
    entry e 64 i64]

def zeroData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runZero (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a s 61)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (a.epoch))
    (grcx : s.regs.get .rcx = addr (a.bit))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (a.validators))
    (grax : s.regs.get .rax = addr (current a)) :
    ∃ t, Ready e a t (if current a = 0 then 219 else 70) ∧
      Segment e s t (zeroLog e a) (zeroData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rdx = addr (a.epoch) ∧
      t.regs.get .rcx = addr (a.bit) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (a.validators) ∧
      t.regs.get .rax = addr (current a) := by
  let s61 := s
  have h61 : Ready e a s61 61 := h
  have b61 : s61.mem.read = s.mem.read := rfl
  generalize st61 : step i61 s61 = s64
  obtain ⟨pc61,l61,df61,m61,zf61,r61⟩ := exec61 h61.live st61.symm
  have p61 := single ha h61 i61 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st61.symm (xs:=[]) rfl
  have h64 : Ready e a s64 64 := h61.store pc61 l61 df61 r61 (by unfold Frame;rw [m61];exact h61.frame) rfl
  have b64 : s64.mem.read = s.mem.read := by rw [m61]
  obtain ⟨s70,h70,p64,m64,r64⟩ := branch64 ha h64 (current a = 0) (by
      simp only [Cc.eval,zf61];rw [grax];rw [beq_iff_eq];exact addrZero (currentLt he))
  have b70 : s70.mem.read = s.mem.read := by rw [m64];exact b64
  exact ⟨_,
    h70,
    (p61.join p64),
    b70,
    (by rw [r64, r61, grdi]),
    (by rw [r64, r61, grdx]),
    (by rw [r64, r61, grcx]),
    (by rw [r64, r61, gr8]),
    (by rw [r64, r61, gr9]),
    (by rw [r64, r61, grax])⟩

end Lantern.Proofs.X86_64.GetUnslashedParticipatingIndices

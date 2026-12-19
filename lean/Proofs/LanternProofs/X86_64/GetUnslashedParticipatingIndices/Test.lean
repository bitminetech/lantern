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

def testLog (e : Env) (_a : Args) : Log := [
    entry e 126 i126,
    entry e 129 i129]

def testData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runTest (ha : admitted e m a) (he : Entry m a)
    (hi : idx < 2^64)
    (h : Ready e a s 126)
    (grdi : s.regs.get .rdi = addr (source a idx))
    (grsi : s.regs.get .rsi = addr (atFlag a idx))
    (grdx : s.regs.get .rdx = addr (a.epoch))
    (grcx : s.regs.get .rcx = addr (a.bit))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (a.validators))
    (gr10 : s.regs.get .r10 = addr (idx))
    (gr11 : s.regs.get .r11 = addr (j)) :
    ∃ t, Ready e a t (if a.validators ≤ idx then 206 else 131) ∧
      Segment e s t (testLog e a) (testData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (source a idx) ∧
      t.regs.get .rsi = addr (atFlag a idx) ∧
      t.regs.get .rdx = addr (a.epoch) ∧
      t.regs.get .rcx = addr (a.bit) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (a.validators) ∧
      t.regs.get .r10 = addr (idx) ∧
      t.regs.get .r11 = addr (j) := by
  let s126 := s
  have h126 : Ready e a s126 126 := h
  have b126 : s126.mem.read = s.mem.read := rfl
  generalize st126 : step i126 s126 = s129
  obtain ⟨pc126,l126,df126,m126,cf126,zf126,r126⟩ := exec126 h126.live st126.symm
  have p126 := single ha h126 i126 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st126.symm (xs:=[]) rfl
  have h129 : Ready e a s129 129 := h126.store pc126 l126 df126 r126 (by unfold Frame;rw [m126];exact h126.frame) rfl
  have b129 : s129.mem.read = s.mem.read := by rw [m126]
  obtain ⟨s131,h131,p129,m129,r129⟩ := branch129 ha h129 (a.validators ≤ idx) (by
      simp [Cc.eval,cf126];rw [gr10,gr9,addrVal hi,addrVal he.validatorsLt])
  have b131 : s131.mem.read = s.mem.read := by rw [m129];exact b129
  exact ⟨_,
    h131,
    (p126.join p129),
    b131,
    (by rw [r129, r126, grdi]),
    (by rw [r129, r126, grsi]),
    (by rw [r129, r126, grdx]),
    (by rw [r129, r126, grcx]),
    (by rw [r129, r126, gr8]),
    (by rw [r129, r126, gr9]),
    (by rw [r129, r126, gr10]),
    (by rw [r129, r126, gr11])⟩

end Lantern.Proofs.X86_64.GetUnslashedParticipatingIndices

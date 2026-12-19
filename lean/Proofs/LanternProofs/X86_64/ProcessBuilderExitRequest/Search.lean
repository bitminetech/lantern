import LanternProofs.ProcessBuilderExitRequest.Access
import LanternProofs.X86_64.ProcessBuilderExitRequest.Extra

namespace Lantern.Proofs.X86_64.ProcessBuilderExitRequest

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.ProcessBuilderExitRequest
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.ProcessBuilderExitRequest
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {pos acc : Nat}

def searchLog (e : Env) (_a : Args) (_idx : Nat) : Log := [
    entry e 20 i20,
    entry e 23 i23]

def searchData (_e : Env) (_a : Args) (_idx : Nat) : List DataAccess := [
    ]


theorem runSearch (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.search idx))
    (_orig : s.mem.read = m)
    (h : Ready e a s 20)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (a.request))
    (grdx : s.regs.get .rdx = addr (a.config))
    (grcx : s.regs.get .rcx = addr (a.size - idx))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (record a idx))
    (gr10 : s.regs.get .r10 = addr (idx)) :
    ∃ t, Ready e a t (if idx = a.size then 229 else 29) ∧
      Segment e s t (searchLog e a idx) (searchData e a idx) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr (a.request) ∧
      t.regs.get .rdx = addr (a.config) ∧
      t.regs.get .rcx = addr (a.size - idx) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (record a idx) ∧
      t.regs.get .r10 = addr (idx) := by
  let s20 := s
  have h20 : Ready e a s20 20 := h
  have b20 : s20.mem.read = s.mem.read := rfl
  have hi : idx ≤ a.size := hp
  generalize st20 : step i20 s20 = s23
  obtain ⟨pc20,l20,df20,m20,zf20,r20⟩ := exec20 h20.live st20.symm
  have p20 := single ha h20 i20 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st20.symm (xs:=[]) rfl
  have h23 : Ready e a s23 23 := h20.store pc20 l20 df20 r20 (by unfold Frame;rw [m20];exact h20.frame) rfl
  have b23 : s23.mem.read = s.mem.read := by rw [m20]
  obtain ⟨s29,h29,p23,m23,r23⟩ := branch23 ha h23 (idx = a.size) (by
      simp only [Cc.eval,zf20];erw [grcx];rw [beq_iff_eq];exact (addrZero (d:=a.size - idx) (by have := bounds he;omega)).trans (by omega))
  have b29 : s29.mem.read = s.mem.read := by rw [m23];exact b23
  exact ⟨_,
    h29,
    (p20.join p23),
    b29,
    (by rw [r23, r20, grdi]),
    (by rw [r23, r20, grsi]),
    (by rw [r23, r20, grdx]),
    (by rw [r23, r20, grcx]),
    (by rw [r23, r20, gr8]),
    (by rw [r23, r20, gr9]),
    (by rw [r23, r20, gr10])⟩

end Lantern.Proofs.X86_64.ProcessBuilderExitRequest

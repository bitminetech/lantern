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

def beginaddressLog (e : Env) (_a : Args) (_idx : Nat) : Log := [
    entry e 97 i97]

def beginaddressData (_e : Env) (_a : Args) (_idx : Nat) : List DataAccess := [
    ]


theorem runBeginAddress (ha : admitted e m a) (_he : Entry m a)
    (hp : permitted a (.beginAddress idx))
    (_orig : s.mem.read = m)
    (h : Ready e a s 97)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (a.request))
    (grdx : s.regs.get .rdx = addr (a.config))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (record a idx))
    (gr10 : s.regs.get .r10 = addr (idx)) :
    ∃ t, Ready e a t 100 ∧
      Segment e s t (beginaddressLog e a idx) (beginaddressData e a idx) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr (a.request) ∧
      t.regs.get .rdx = addr (a.config) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (record a idx) ∧
      t.regs.get .r10 = addr (idx) ∧
      t.regs.get .r11 = addr (0) := by
  let s97 := s
  have h97 : Ready e a s97 97 := h
  have b97 : s97.mem.read = s.mem.read := rfl
  have hi : idx < a.size := hp
  generalize st97 : step i97 s97 = s100
  obtain ⟨pc97,l97,df97,m97,d97,r97⟩ := exec97 h97.live st97.symm
  have p97 := single ha h97 i97 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st97.symm (xs:=[]) rfl
  have h100 : Ready e a s100 100 := h97.move pc97 l97 df97 m97 .r11 (by simp [sysvCalleeSaved])
    r97 (by rw [r97 _ (by decide)];exact h97.slot)
  have x97 : s100.regs.get .r11 = addr (0) := by exact d97
  have b100 : s100.mem.read = s.mem.read := by rw [m97]
  exact ⟨_,
    h100,
    p97,
    b100,
    (by rw [r97 .rdi (by decide), grdi]),
    (by rw [r97 .rsi (by decide), grsi]),
    (by rw [r97 .rdx (by decide), grdx]),
    (by rw [r97 .r8 (by decide), gr8]),
    (by rw [r97 .r9 (by decide), gr9]),
    (by rw [r97 .r10 (by decide), gr10]),
    x97⟩

end Lantern.Proofs.X86_64.ProcessBuilderExitRequest

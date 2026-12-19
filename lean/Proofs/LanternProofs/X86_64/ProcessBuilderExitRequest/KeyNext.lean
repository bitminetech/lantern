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

def keynextLog (e : Env) (_a : Args) (_idx : Nat) (_k : Nat) : Log := [
    entry e 43 i43,
    entry e 47 i47,
    entry e 51 i51]

def keynextData (_e : Env) (_a : Args) (_idx : Nat) (_k : Nat) : List DataAccess := [
    ]


theorem runKeyNext (ha : admitted e m a) (_he : Entry m a)
    (hp : permitted a (.keyNext idx k))
    (_orig : s.mem.read = m)
    (h : Ready e a s 43)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (a.request))
    (grdx : s.regs.get .rdx = addr (a.config))
    (grcx : s.regs.get .rcx = addr (a.size - idx))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (record a idx))
    (gr10 : s.regs.get .r10 = addr (idx))
    (gr11 : s.regs.get .r11 = addr (k)) :
    ∃ t, Ready e a t (if k+4 ≠ 48 then 32 else 53) ∧
      Segment e s t (keynextLog e a idx k) (keynextData e a idx k) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr (a.request) ∧
      t.regs.get .rdx = addr (a.config) ∧
      t.regs.get .rcx = addr (a.size - idx) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (record a idx) ∧
      t.regs.get .r10 = addr (idx) ∧
      t.regs.get .r11 = addr ((k+4)) := by
  let s43 := s
  have h43 : Ready e a s43 43 := h
  have b43 : s43.mem.read = s.mem.read := rfl
  obtain ⟨hi,hk,le⟩ := hp
  generalize st43 : step i43 s43 = s47
  obtain ⟨pc43,l43,df43,m43,d43,r43⟩ := exec43 h43.live st43.symm
  have p43 := single ha h43 i43 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st43.symm (xs:=[]) rfl
  have h47 : Ready e a s47 47 := h43.move pc43 l43 df43 m43 .r11 (by simp [sysvCalleeSaved])
    r43 (by rw [r43 _ (by decide)];exact h43.slot)
  have x43 : s47.regs.get .r11 = addr (k+4) := by rw [d43,gr11];exact (plusAddr _ 4 _ rfl)
  have b47 : s47.mem.read = s.mem.read := by rw [m43]
  generalize st47 : step i47 s47 = s51
  obtain ⟨pc47,l47,df47,m47,zf47,r47⟩ := exec47 h47.live st47.symm
  have p47 := single ha h47 i47 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st47.symm (xs:=[]) rfl
  have h51 : Ready e a s51 51 := h47.store pc47 l47 df47 r47 (by unfold Frame;rw [m47];exact h47.frame) rfl
  have b51 : s51.mem.read = s.mem.read := by rw [m47];exact b47
  obtain ⟨s53,h53,p51,m51,r51⟩ := branch51 ha h51 (k+4 ≠ 48) (by
      simp only [Cc.eval,zf47];erw [x43];rw [Bool.not_eq_true',beq_eq_false_iff_ne];exact subNe (by omega) (by decide))
  have b53 : s53.mem.read = s.mem.read := by rw [m51];exact b51
  exact ⟨_,
    h53,
    ((p43.join p47).join p51),
    b53,
    (by rw [r51, r47, r43 .rdi (by decide), grdi]),
    (by rw [r51, r47, r43 .rsi (by decide), grsi]),
    (by rw [r51, r47, r43 .rdx (by decide), grdx]),
    (by rw [r51, r47, r43 .rcx (by decide), grcx]),
    (by rw [r51, r47, r43 .r8 (by decide), gr8]),
    (by rw [r51, r47, r43 .r9 (by decide), gr9]),
    (by rw [r51, r47, r43 .r10 (by decide), gr10]),
    (by rw [r51, r47, x43])⟩

end Lantern.Proofs.X86_64.ProcessBuilderExitRequest

import LanternProofs.AddBuilderScan
import LanternProofs.AddBuilderToRegistry
import LanternProofs.X86_64.AddBuilderToRegistry.Branches

namespace Lantern.Proofs.X86_64.AddBuilderToRegistry

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.AddBuilderToRegistry
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.AddBuilderToRegistry
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}

def nextLog (e : Env) (_a : Args) : Log := [
    entry e 43 i43,
    entry e 47 i47,
    entry e 51 i51]

def nextData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runNext (ha : admitted e m a)
    (h : Ready e a s 43) (orig : s.mem.read = m)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (a.key))
    (grdx : s.regs.get .rdx = addr (a.version))
    (grcx : s.regs.get .rcx = addr (a.recipient))
    (gr8 : s.regs.get .r8 = addr (a.amount))
    (gr9 : s.regs.get .r9 = addr (a.slot))
    (grax : s.regs.get .rax = addr (pos a idx))
    (gr11 : s.regs.get .r11 = addr (now m a))
    (gr10 : s.regs.get .r10 = addr (n+1)) :
    ∃ t, Ready e a t 25 ∧
      Segment e s t (nextLog e a) (nextData e a) ∧
      t.mem.read = m ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr (a.key) ∧
      t.regs.get .rdx = addr (a.version) ∧
      t.regs.get .rcx = addr (a.recipient) ∧
      t.regs.get .r8 = addr (a.amount) ∧
      t.regs.get .r9 = addr (a.slot) ∧
      t.regs.get .rax = addr (pos a (idx+1)) ∧
      t.regs.get .r11 = addr (now m a) ∧
      t.regs.get .r10 = addr (n) := by
  let s43 := s
  have h43 : Ready e a s43 43 := h
  have b43 : s43.mem.read = m := orig
  generalize st43 : step i43 s43 = s47
  obtain ⟨pc43,l43,df43,m43,d43,r43⟩ := exec43 h43.live st43.symm
  have p43 := single ha h43 i43 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st43.symm (xs:=[]) rfl
  have h47 : Ready e a s47 47 := h43.move pc43 l43 df43 m43 .rax (by simp [sysvCalleeSaved])
    r43 (by rw [r43 _ (by decide)];exact h43.slot)
  have x43 : s47.regs.get .rax = addr (pos a (idx+1)) := by rw [d43,grax];exact nextPos a idx
  have b47 : s47.mem.read = m := by rw [m43];exact b43
  generalize st47 : step i47 s47 = s51
  obtain ⟨pc47,l47,df47,m47,d47,r47⟩ := exec47 h47.live st47.symm
  have p47 := single ha h47 i47 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st47.symm (xs:=[]) rfl
  have h51 : Ready e a s51 51 := h47.move pc47 l47 df47 m47 .r10 (by simp [sysvCalleeSaved])
    r47 (by rw [r47 _ (by decide)];exact h47.slot)
  have x47 : s51.regs.get .r10 = addr (n) := by rw [d47,r43 .r10 (by decide),gr10,decOne]
  have b51 : s51.mem.read = m := by rw [m47];exact b47
  obtain ⟨s53,h53,p51,m51,r51⟩ := back ha h51
  have b53 : s53.mem.read = m := by rw [m51];exact b51
  exact ⟨_,
    h53,
    ((p43.join p47).join p51),
    b53,
    (by rw [r51, r47 .rdi (by decide), r43 .rdi (by decide), grdi]),
    (by rw [r51, r47 .rsi (by decide), r43 .rsi (by decide), grsi]),
    (by rw [r51, r47 .rdx (by decide), r43 .rdx (by decide), grdx]),
    (by rw [r51, r47 .rcx (by decide), r43 .rcx (by decide), grcx]),
    (by rw [r51, r47 .r8 (by decide), r43 .r8 (by decide), gr8]),
    (by rw [r51, r47 .r9 (by decide), r43 .r9 (by decide), gr9]),
    (by rw [r51, r47 .rax (by decide), x43]),
    (by rw [r51, r47 .r11 (by decide), r43 .r11 (by decide), gr11]),
    (by rw [r51, x47])⟩

end Lantern.Proofs.X86_64.AddBuilderToRegistry

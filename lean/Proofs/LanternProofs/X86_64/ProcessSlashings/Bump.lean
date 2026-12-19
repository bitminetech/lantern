import LanternProofs.SlashingPenaltyAgreement
import LanternProofs.X86_64.ProcessSlashings.CpuLemmas

namespace Lantern.Proofs.X86_64.ProcessSlashings

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.ProcessSlashings
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.ProcessSlashings
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {acc : Nat} {xs : Array UInt64}
def bumpLog (e : Env) (_a : Args) : Log := [
    entry e 180 i180,
    entry e 184 i184,
    entry e 188 i188,
    entry e 191 i191]

def bumpData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runBump (ha : admitted e m a) (_he : Entry m a)
    (hi : idx+4 ≤ window a.preset)
    (h : Ready e a s 180)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr11 : s.regs.get .r11 = addr (stake a))
    (gr8 : s.regs.get .r8 = addr (window a.preset - idx))
    (grsi : s.regs.get .rsi = addr (slash a idx))
    (grax : s.regs.get .rax = addr (acc)) :
    ∃ t, Ready e a t (if idx+4 < window a.preset then 129 else 193) ∧
      Segment e s t (bumpLog e a) (bumpData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .r11 = addr (stake a) ∧
      t.regs.get .r8 = addr (window a.preset-(idx+4)) ∧
      t.regs.get .rsi = addr (slash a (idx+4)) ∧
      t.regs.get .rax = addr (acc) := by
  let s180 := s
  have h180 : Ready e a s180 180 := h
  have b180 : s180.mem.read = s.mem.read := rfl
  generalize st180 : step i180 s180 = s184
  obtain ⟨pc180,l180,df180,m180,cf180,d180,r180⟩ := exec180 h180.live st180.symm
  have p180 := single ha h180 i180 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st180.symm (xs:=[]) rfl
  have h184 : Ready e a s184 184 := h180.move pc180 l180 df180 m180 .rsi (by simp [sysvCalleeSaved])
    r180 (by rw [r180 _ (by decide)];exact h180.slot)
  have x180 : s184.regs.get .rsi = addr (slash a (idx+4)) := by rw [d180,grsi];exact plusAddr (slash a idx) (32) (slash a (idx+4)) (by unfold slash;omega)
  have b184 : s184.mem.read = s.mem.read := by rw [m180]
  generalize st184 : step i184 s184 = s188
  obtain ⟨pc184,l184,df184,m184,d184,r184⟩ := exec184 h184.live st184.symm
  have p184 := single ha h184 i184 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st184.symm (xs:=[]) rfl
  have h188 : Ready e a s188 188 := h184.move pc184 l184 df184 m184 .r8 (by simp [sysvCalleeSaved])
    r184 (by rw [r184 _ (by decide)];exact h184.slot)
  have x184 : s188.regs.get .r8 = addr (window a.preset-(idx+4)) := by rw [d184,r180 .r8 (by decide),gr8,nonzero4 a hi]
  have b188 : s188.mem.read = s.mem.read := by rw [m184];exact b184
  generalize st188 : step i188 s188 = s191
  obtain ⟨pc188,l188,df188,m188,zf188,r188⟩ := exec188 h188.live st188.symm
  have p188 := single ha h188 i188 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st188.symm (xs:=[]) rfl
  have h191 : Ready e a s191 191 := h188.store pc188 l188 df188 r188 (by unfold Frame;rw [m188];exact h188.frame) rfl
  have b191 : s191.mem.read = s.mem.read := by rw [m188];exact b188
  obtain ⟨s193,h193,p191,m191,r191⟩ := branch191 ha h191 (idx+4 < window a.preset) (by
      simp only [Cc.eval,zf188];rw [x184];rw [Bool.not_eq_true',beq_eq_false_iff_ne];exact test4 a idx)
  have b193 : s193.mem.read = s.mem.read := by rw [m191];exact b191
  exact ⟨_,
    h193,
    (((p180.join p184).join p188).join p191),
    b193,
    (by rw [r191, r188, r184 .rdi (by decide), r180 .rdi (by decide), grdi]),
    (by rw [r191, r188, r184 .rcx (by decide), r180 .rcx (by decide), grcx]),
    (by rw [r191, r188, r184 .r11 (by decide), r180 .r11 (by decide), gr11]),
    (by rw [r191, r188, x184]),
    (by rw [r191, r188, r184 .rsi (by decide), x180]),
    (by rw [r191, r188, r184 .rax (by decide), r180 .rax (by decide), grax])⟩

end Lantern.Proofs.X86_64.ProcessSlashings

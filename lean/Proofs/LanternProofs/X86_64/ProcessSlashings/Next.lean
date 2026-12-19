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
def nextLog (e : Env) (_a : Args) : Log := [
    entry e 87 i87,
    entry e 94 i94,
    entry e 98 i98]

def nextData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runNext (ha : admitted e m a) (_he : Entry m a)
    (hi : idx < a.validators)
    (h : Ready e a s 87)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr8 : s.regs.get .r8 = addr (a.validators - idx))
    (grsi : s.regs.get .rsi = addr (record a idx))
    (grdx : s.regs.get .rdx = addr (current a))
    (gr11 : s.regs.get .r11 = addr (acc)) :
    ∃ t, Ready e a t 51 ∧
      Segment e s t (nextLog e a) (nextData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .r8 = addr (a.validators-(idx+1)) ∧
      t.regs.get .rsi = addr (record a (idx+1)) ∧
      t.regs.get .rdx = addr (current a) ∧
      t.regs.get .r11 = addr (acc) := by
  let s87 := s
  have h87 : Ready e a s87 87 := h
  have b87 : s87.mem.read = s.mem.read := rfl
  generalize st87 : step i87 s87 = s94
  obtain ⟨pc87,l87,df87,m87,cf87,d87,r87⟩ := exec87 h87.live st87.symm
  have p87 := single ha h87 i87 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st87.symm (xs:=[]) rfl
  have h94 : Ready e a s94 94 := h87.move pc87 l87 df87 m87 .rsi (by simp [sysvCalleeSaved])
    r87 (by rw [r87 _ (by decide)];exact h87.slot)
  have x87 : s94.regs.get .rsi = addr (record a (idx+1)) := by rw [d87,grsi];exact plusAddr (record a idx) (128) (record a (idx+1)) (by unfold record;omega)
  have b94 : s94.mem.read = s.mem.read := by rw [m87]
  generalize st94 : step i94 s94 = s98
  obtain ⟨pc94,l94,df94,m94,d94,r94⟩ := exec94 h94.live st94.symm
  have p94 := single ha h94 i94 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st94.symm (xs:=[]) rfl
  have h98 : Ready e a s98 98 := h94.move pc94 l94 df94 m94 .r8 (by simp [sysvCalleeSaved])
    r94 (by rw [r94 _ (by decide)];exact h94.slot)
  have x94 : s98.regs.get .r8 = addr (a.validators-(idx+1)) := by rw [d94,r87 .r8 (by decide),gr8,decLeft hi]
  have b98 : s98.mem.read = s.mem.read := by rw [m94];exact b94
  obtain ⟨s100,h100,p98,m98,r98⟩ := back98 ha h98
  have b100 : s100.mem.read = s.mem.read := by rw [m98];exact b98
  exact ⟨_,
    h100,
    ((p87.join p94).join p98),
    b100,
    (by rw [r98, r94 .rdi (by decide), r87 .rdi (by decide), grdi]),
    (by rw [r98, r94 .rcx (by decide), r87 .rcx (by decide), grcx]),
    (by rw [r98, x94]),
    (by rw [r98, r94 .rsi (by decide), x87]),
    (by rw [r98, r94 .rdx (by decide), r87 .rdx (by decide), grdx]),
    (by rw [r98, r94 .r11 (by decide), r87 .r11 (by decide), gr11])⟩

end Lantern.Proofs.X86_64.ProcessSlashings

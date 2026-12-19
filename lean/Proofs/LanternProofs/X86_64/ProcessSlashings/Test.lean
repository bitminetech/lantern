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
def testLog (e : Env) (_a : Args) : Log := [
    entry e 51 i51,
    entry e 54 i54]

def testData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runTest (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a s 51)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr8 : s.regs.get .r8 = addr (a.validators - idx))
    (grsi : s.regs.get .rsi = addr (record a idx))
    (grdx : s.regs.get .rdx = addr (current a))
    (gr11 : s.regs.get .r11 = addr (acc)) :
    ∃ t, Ready e a t (if a.validators - idx = 0 then 100 else 56) ∧
      Segment e s t (testLog e a) (testData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .r8 = addr (a.validators - idx) ∧
      t.regs.get .rsi = addr (record a idx) ∧
      t.regs.get .rdx = addr (current a) ∧
      t.regs.get .r11 = addr (acc) := by
  let s51 := s
  have h51 : Ready e a s51 51 := h
  have b51 : s51.mem.read = s.mem.read := rfl
  generalize st51 : step i51 s51 = s54
  obtain ⟨pc51,l51,df51,m51,zf51,r51⟩ := exec51 h51.live st51.symm
  have p51 := single ha h51 i51 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st51.symm (xs:=[]) rfl
  have h54 : Ready e a s54 54 := h51.store pc51 l51 df51 r51 (by unfold Frame;rw [m51];exact h51.frame) rfl
  have b54 : s54.mem.read = s.mem.read := by rw [m51]
  obtain ⟨s56,h56,p54,m54,r54⟩ := branch54 ha h54 (a.validators - idx = 0) (by
      simp only [Cc.eval,zf51];rw [gr8];rw [beq_iff_eq];exact addrZero (leftLt he idx))
  have b56 : s56.mem.read = s.mem.read := by rw [m54];exact b54
  exact ⟨_,
    h56,
    (p51.join p54),
    b56,
    (by rw [r54, r51, grdi]),
    (by rw [r54, r51, grcx]),
    (by rw [r54, r51, gr8]),
    (by rw [r54, r51, grsi]),
    (by rw [r54, r51, grdx]),
    (by rw [r54, r51, gr11])⟩

end Lantern.Proofs.X86_64.ProcessSlashings

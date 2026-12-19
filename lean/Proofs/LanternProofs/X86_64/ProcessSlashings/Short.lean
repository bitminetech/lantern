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
def shortLog (e : Env) (_a : Args) : Log := [
    entry e 443 i443]

def shortData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runShort (ha : admitted e m a)
    (h : Ready e a s 443) :
    ∃ t, Ready e a t 448 ∧
      Segment e s t (shortLog e a) (shortData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rax = addr (1) := by
  let s443 := s
  have h443 : Ready e a s443 443 := h
  have b443 : s443.mem.read = s.mem.read := rfl
  generalize st443 : step i443 s443 = s448
  obtain ⟨pc443,l443,df443,m443,d443,r443⟩ := exec443 h443.live st443.symm
  have p443 := single ha h443 i443 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st443.symm (xs:=[]) rfl
  have h448 : Ready e a s448 448 := h443.move pc443 l443 df443 m443 .rax (by simp [sysvCalleeSaved])
    r443 (by rw [r443 _ (by decide)];exact h443.slot)
  have x443 : s448.regs.get .rax = addr (1) := by exact d443
  have b448 : s448.mem.read = s.mem.read := by rw [m443]
  exact ⟨_,
    h448,
    p443,
    b448,
    x443⟩

end Lantern.Proofs.X86_64.ProcessSlashings

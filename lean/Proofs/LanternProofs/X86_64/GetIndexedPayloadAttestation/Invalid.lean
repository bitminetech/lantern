import LanternProofs.PayloadIndexArithmetic
import LanternProofs.X86_64.GetIndexedPayloadAttestation.CpuLemmas

namespace Lantern.Proofs.X86_64.GetIndexedPayloadAttestation

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetIndexedPayloadAttestation
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.GetIndexedPayloadAttestation
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.GetPtc (count width slotsPerEpoch)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {j : Nat}
def invalidLog (e : Env) (_a : Args) : Log := [
    entry e 259 i259]

def invalidData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runInvalid (ha : admitted e m a)
    (h : Ready e a s 259) :
    ∃ t, Ready e a t 264 ∧
      Segment e s t (invalidLog e a) (invalidData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rax = addr (71) := by
  let s259 := s
  have h259 : Ready e a s259 259 := h
  have b259 : s259.mem.read = s.mem.read := rfl
  generalize st259 : step i259 s259 = s264
  obtain ⟨pc259,l259,df259,m259,d259,r259⟩ := exec259 h259.live st259.symm
  have p259 := single ha h259 i259 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st259.symm (xs:=[]) rfl
  have h264 : Ready e a s264 264 := h259.move pc259 l259 df259 m259 .rax (by simp [sysvCalleeSaved])
    r259 (by rw [r259 _ (by decide)];exact h259.slot)
  have x259 : s264.regs.get .rax = addr (71) := by exact d259
  have b264 : s264.mem.read = s.mem.read := by rw [m259]
  exact ⟨_,
    h264,
    p259,
    b264,
    x259⟩

end Lantern.Proofs.X86_64.GetIndexedPayloadAttestation

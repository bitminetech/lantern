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
def shortLog (e : Env) (_a : Args) : Log := [
    entry e 253 i253]

def shortData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runShort (ha : admitted e m a)
    (h : Ready e a s 253) :
    ∃ t, Ready e a t 258 ∧
      Segment e s t (shortLog e a) (shortData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rax = addr (1) := by
  let s253 := s
  have h253 : Ready e a s253 253 := h
  have b253 : s253.mem.read = s.mem.read := rfl
  generalize st253 : step i253 s253 = s258
  obtain ⟨pc253,l253,df253,m253,d253,r253⟩ := exec253 h253.live st253.symm
  have p253 := single ha h253 i253 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st253.symm (xs:=[]) rfl
  have h258 : Ready e a s258 258 := h253.move pc253 l253 df253 m253 .rax (by simp [sysvCalleeSaved])
    r253 (by rw [r253 _ (by decide)];exact h253.slot)
  have x253 : s258.regs.get .rax = addr (1) := by exact d253
  have b258 : s258.mem.read = s.mem.read := by rw [m253]
  exact ⟨_,
    h258,
    p253,
    b258,
    x253⟩

end Lantern.Proofs.X86_64.GetIndexedPayloadAttestation

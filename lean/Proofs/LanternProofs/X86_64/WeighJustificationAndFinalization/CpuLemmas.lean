import LanternProofs.JustificationSpans
import LanternProofs.X86_64.WeighJustificationAndFinalization.Branches

namespace Lantern.Proofs.X86_64.WeighJustificationAndFinalization

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.WeighJustificationAndFinalization
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.WeighJustificationAndFinalization
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {src : Nat}

theorem sameAddr {x y : Nat} (hx : x < 2^64) (hy : y < 2^64) :
    addr x = addr y ↔ x = y := by
  rw [← BitVec.toNat_inj,addrVal hx,addrVal hy]
theorem wordEq {x y : Nat} (hx : x < 2^64) (hy : y < 2^64) :
    (addr x - addr y == 0) = true ↔ x = y := by
  rw [beq_iff_eq,← sameAddr hx hy]
  constructor
  · intro h
    have ha := congrArg (· + addr y) h
    simpa [BitVec.sub_add_cancel] using ha
  · intro h;rw [h,BitVec.sub_self];rfl
theorem notEq {x y : Nat} (hx : x < 2^64) (hy : y < 2^64) :
    (!(addr x - addr y == 0)) = true ↔ x ≠ y := by
  rw [Bool.not_eq_true',← Bool.not_eq_true,wordEq hx hy]


end Lantern.Proofs.X86_64.WeighJustificationAndFinalization

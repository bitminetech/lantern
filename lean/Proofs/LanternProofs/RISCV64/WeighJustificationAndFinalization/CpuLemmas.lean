import LanternProofs.JustificationSpans
import LanternProofs.RISCV64.WeighJustificationAndFinalization.Branches

noncomputable section
namespace Lantern.Proofs.RISCV64.WeighJustificationAndFinalization

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.WeighJustificationAndFinalization
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.WeighJustificationAndFinalization

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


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


end Lantern.Proofs.RISCV64.WeighJustificationAndFinalization

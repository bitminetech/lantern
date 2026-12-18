import LanternProofs.RISCV64.AppMetObs.Program
noncomputable section
namespace Lantern.Proofs.RISCV64.AppMetObs

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.AppMetObs
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 2600000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)

open lantern_zero_deltas (csave crestore cimm cmove caddi wideAdd ret auipcInst jalrInst accesses)
variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n : Nat}
  {m b : Lantern.Reference.Memory} {a : Args}
theorem pack (w : BitVec 32) :
    Eq (α:=BitVec 32) (((w.extractLsb' 24 8 ++ w.extractLsb' 16 8) ++ w.extractLsb' 8 8) ++ w.extractLsb' 0 8) w := by
  bv_normalize

theorem word4 (d : Reloc) : word d 4 = upper d.hi := pack (upper d.hi)
theorem word8 (d : Reloc) : word d 8 = lower d.lo := pack (lower d.lo)
theorem wide4 (d : Reloc) : isRVC (half d 4) = false := by
  change isRVC (((upper d.hi).extractLsb' 8 8) ++ ((upper d.hi).extractLsb' 0 8)) = false
  unfold isRVC
  rw [show Sail.BitVec.extractLsb _ 1 0 = 3#2 by
    unfold Sail.BitVec.extractLsb BitVec.extractLsb upper;bv_normalize]
  rfl
theorem wide8 (d : Reloc) : isRVC (half d 8) = false := by
  change isRVC (((lower d.lo).extractLsb' 8 8) ++ ((lower d.lo).extractLsb' 0 8)) = false
  unfold isRVC
  rw [show Sail.BitVec.extractLsb _ 1 0 = 3#2 by
    unfold Sail.BitVec.extractLsb BitVec.extractLsb lower;bv_normalize]
  rfl

theorem decode4 (d : Reloc) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 d m 4 (auipcInst d.hi) := by
  rw [Dec32, word4]
  exact lantern_zero_deltas.auipcDecoded m b.bare _

theorem decode8 (d : Reloc) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 d m 8 (jalrInst d.lo) := by
  rw [Dec32, word8]
  exact lantern_zero_deltas.jalrDecoded m b.bare _

end Lantern.Proofs.RISCV64.AppMetObs

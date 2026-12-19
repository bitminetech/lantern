import LanternReference.GetIndexForNewBuilder
import LanternProofs.RISCV64.ProcessSlashings.Program

noncomputable section
namespace Lantern.Proofs.RISCV64.ProcessSlashings

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ProcessSlashings
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args}

theorem decode120 (pr : Mode) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr m 120 (addi 11 11 (match pr with | .phase0 => 328 | .altair => 328 | .bellatrix => 328 | .electra => 328 | .smallAltair => 2376 | .smallBellatrix => 2376 | .smallElectra => 2376)) := by
  have h : word pr 120 = (match pr with | .phase0 => 0x14858593#32 | .altair => 0x14858593#32 | .bellatrix => 0x14858593#32 | .electra => 0x14858593#32 | .smallAltair => 0x94858593#32 | .smallBellatrix => 0x94858593#32 | .smallElectra => 0x94858593#32) := by cases pr <;> decide
  rw [Dec32,h]
  cases pr
  all_goals
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]

theorem decode124 (pr : Mode) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr m 124 (alu 11 10 11 .ADD) := by
  have h : word pr 124 = 0xb505b3#32 := by cases pr <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]

theorem decode128 (pr : Mode) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr m 128 (high 14 (match pr with | .phase0 => 2 | .altair => 2 | .bellatrix => 2 | .electra => 2 | .smallAltair => 0 | .smallBellatrix => 0 | .smallElectra => 0)) := by
  have h : word pr 128 = (match pr with | .phase0 => 0x2737#32 | .altair => 0x2737#32 | .bellatrix => 0x2737#32 | .electra => 0x2737#32 | .smallAltair => 0x737#32 | .smallBellatrix => 0x737#32 | .smallElectra => 0x737#32) := by cases pr <;> decide
  rw [Dec32,h]
  cases pr
  all_goals
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]

theorem decode132 (pr : Mode) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr m 132 (addi 14 14 (match pr with | .phase0 => 0 | .altair => 0 | .bellatrix => 0 | .electra => 0 | .smallAltair => 64 | .smallBellatrix => 64 | .smallElectra => 64)) := by
  have h : word pr 132 = (match pr with | .phase0 => 0x70713#32 | .altair => 0x70713#32 | .bellatrix => 0x70713#32 | .electra => 0x70713#32 | .smallAltair => 0x4070713#32 | .smallBellatrix => 0x4070713#32 | .smallElectra => 0x4070713#32) := by cases pr <;> decide
  rw [Dec32,h]
  cases pr
  all_goals
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]

theorem decode136 (pr : Mode) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr m 136 (addi 5 0 0) := by
  have h : word pr 136 = 0x293#32 := by cases pr <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]

end Lantern.Proofs.RISCV64.ProcessSlashings

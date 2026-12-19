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

theorem decode240 (pr : Mode) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr m 240 (alu 15 10 15 .ADD) := by
  have h : word pr 240 = 0xf507b3#32 := by cases pr <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]

theorem decode244 (pr : Mode) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr m 244 (readAt 10 10 48) := by
  have h : word pr 244 = 0x3053503#32 := by cases pr <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]

theorem decode248 (pr : Mode) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr m 248 (shift 10 10 (if pr.preset = .mainnet then 5 else 3) .SRLI) := by
  have h : word pr 248 = (match pr with | .phase0 => 0x555513#32 | .altair => 0x555513#32 | .bellatrix => 0x555513#32 | .electra => 0x555513#32 | .smallAltair => 0x355513#32 | .smallBellatrix => 0x355513#32 | .smallElectra => 0x355513#32) := by cases pr <;> decide
  rw [Dec32,h]
  cases pr
  all_goals
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]

theorem decode252 (pr : Mode) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr m 252 (high 5 (match pr with | .phase0 => 1 | .altair => 1 | .bellatrix => 1 | .electra => 1 | .smallAltair => 0 | .smallBellatrix => 0 | .smallElectra => 0)) := by
  have h : word pr 252 = (match pr with | .phase0 => 0x12b7#32 | .altair => 0x12b7#32 | .bellatrix => 0x12b7#32 | .electra => 0x12b7#32 | .smallAltair => 0x2b7#32 | .smallBellatrix => 0x2b7#32 | .smallElectra => 0x2b7#32) := by cases pr <;> decide
  rw [Dec32,h]
  cases pr
  all_goals
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]

theorem decode256 (pr : Mode) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr m 256 (addi 5 5 (match pr with | .phase0 => 0 | .altair => 0 | .bellatrix => 0 | .electra => 0 | .smallAltair => 32 | .smallBellatrix => 32 | .smallElectra => 32)) := by
  have h : word pr 256 = (match pr with | .phase0 => 0x28293#32 | .altair => 0x28293#32 | .bellatrix => 0x28293#32 | .electra => 0x28293#32 | .smallAltair => 0x2028293#32 | .smallBellatrix => 0x2028293#32 | .smallElectra => 0x2028293#32) := by cases pr <;> decide
  rw [Dec32,h]
  cases pr
  all_goals
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]

end Lantern.Proofs.RISCV64.ProcessSlashings

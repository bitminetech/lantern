import LanternProofs.RISCV64.AddValidatorToRegistry.Program

noncomputable section
namespace Lantern.Proofs.RISCV64.AddValidatorToRegistry

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Reference.AddValidatorToRegistry hiding shift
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

theorem decode0 (pr : Profile) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr m 0 (high 14 (match pr with | .mainPhase => 128 | .mainAltair => 128 | .mainBellatrix => 128 | .mainElectra => 128 | .mainGloas => 128 | .miniPhase => 1 | .miniAltair => 1 | .miniBellatrix => 1 | .miniElectra => 1 | .miniGloas => 1)) := by
  have h : word pr 0 = (match pr with | .mainPhase => 0x80737#32 | .mainAltair => 0x80737#32 | .mainBellatrix => 0x80737#32 | .mainElectra => 0x80737#32 | .mainGloas => 0x80737#32 | .miniPhase => 0x1737#32 | .miniAltair => 0x1737#32 | .miniBellatrix => 0x1737#32 | .miniElectra => 0x1737#32 | .miniGloas => 0x1737#32) := by cases pr <;> decide
  rw [Dec32,h]
  cases pr
  all_goals
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]

theorem decode4 (pr : Profile) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr m 4 (addi 14 14 296) := by
  have h : word pr 4 = 0x12870713#32 := by cases pr <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]

theorem decode8 (pr : Profile) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr m 8 (alu 14 10 14 .ADD) := by
  have h : word pr 8 = 0xe50733#32 := by cases pr <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]

theorem decode12 (pr : Profile) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr m 12 (readAt 15 14 8) := by
  have h : word pr 12 = 0x873783#32 := by cases pr <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]

theorem decode16 (pr : Profile) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr m 16 (shift 16 15 (match pr with | .mainPhase => 40 | .mainAltair => 40 | .mainBellatrix => 40 | .mainElectra => 40 | .mainGloas => 63 | .miniPhase => 40 | .miniAltair => 40 | .miniBellatrix => 40 | .miniElectra => 40 | .miniGloas => 63) .SRLI) := by
  have h : word pr 16 = (match pr with | .mainPhase => 0x287d813#32 | .mainAltair => 0x287d813#32 | .mainBellatrix => 0x287d813#32 | .mainElectra => 0x287d813#32 | .mainGloas => 0x3f7d813#32 | .miniPhase => 0x287d813#32 | .miniAltair => 0x287d813#32 | .miniBellatrix => 0x287d813#32 | .miniElectra => 0x287d813#32 | .miniGloas => 0x3f7d813#32) := by cases pr <;> decide
  rw [Dec32,h]
  cases pr
  all_goals
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]

end Lantern.Proofs.RISCV64.AddValidatorToRegistry

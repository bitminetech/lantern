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

theorem decode100 (pr : Profile) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr m 100 (alu 16 30 29 .SUB) := by
  have h : word pr 100 = 0x41df0833#32 := by cases pr <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]

theorem decode104 (pr : Profile) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr m 104 (br 15 16 (312) .BGEU) := by
  have h : word pr 104 = 0x1307fc63#32 := by cases pr <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]

theorem decode108 (pr : Profile) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr m 108 (high 16 (match pr with | .mainPhase => 0 | .mainAltair => 0 | .mainBellatrix => 668 | .mainElectra => 668 | .mainGloas => 668 | .miniPhase => 0 | .miniAltair => 0 | .miniBellatrix => 3 | .miniElectra => 3 | .miniGloas => 3)) := by
  have h : word pr 108 = (match pr with | .mainPhase => 0x837#32 | .mainAltair => 0x837#32 | .mainBellatrix => 0x29c837#32 | .mainElectra => 0x29c837#32 | .mainGloas => 0x29c837#32 | .miniPhase => 0x837#32 | .miniAltair => 0x837#32 | .miniBellatrix => 0x3837#32 | .miniElectra => 0x3837#32 | .miniGloas => 0x3837#32) := by cases pr <;> decide
  rw [Dec32,h]
  cases pr
  all_goals
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]

theorem decode112 (pr : Profile) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr m 112 (addi 16 16 (match pr with | .mainPhase => 0 | .mainAltair => 0 | .mainBellatrix => 600 | .mainElectra => 600 | .mainGloas => 648 | .miniPhase => 0 | .miniAltair => 0 | .miniBellatrix => 2136 | .miniElectra => 2136 | .miniGloas => 2184)) := by
  have h : word pr 112 = (match pr with | .mainPhase => 0x80813#32 | .mainAltair => 0x80813#32 | .mainBellatrix => 0x25880813#32 | .mainElectra => 0x25880813#32 | .mainGloas => 0x28880813#32 | .miniPhase => 0x80813#32 | .miniAltair => 0x80813#32 | .miniBellatrix => 0x85880813#32 | .miniElectra => 0x85880813#32 | .miniGloas => 0x88880813#32) := by cases pr <;> decide
  rw [Dec32,h]
  cases pr
  all_goals
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]

theorem decode116 (pr : Profile) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr m 116 (alu 16 10 16 .ADD) := by
  have h : word pr 116 = 0x1050833#32 := by cases pr <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]

end Lantern.Proofs.RISCV64.AddValidatorToRegistry

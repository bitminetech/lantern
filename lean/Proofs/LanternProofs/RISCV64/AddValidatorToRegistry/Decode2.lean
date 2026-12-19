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

theorem decode40 (pr : Profile) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr m 40 (br 15 16 (376) .BGEU) := by
  have h : word pr 40 = 0x1707fc63#32 := by cases pr <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]

theorem decode44 (pr : Profile) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr m 44 (high 6 (match pr with | .mainPhase => 656 | .mainAltair => 656 | .mainBellatrix => 656 | .mainElectra => 656 | .mainGloas => 656 | .miniPhase => 2 | .miniAltair => 2 | .miniBellatrix => 2 | .miniElectra => 2 | .miniGloas => 2)) := by
  have h : word pr 44 = (match pr with | .mainPhase => 0x290337#32 | .mainAltair => 0x290337#32 | .mainBellatrix => 0x290337#32 | .mainElectra => 0x290337#32 | .mainGloas => 0x290337#32 | .miniPhase => 0x2337#32 | .miniAltair => 0x2337#32 | .miniBellatrix => 0x2337#32 | .miniElectra => 0x2337#32 | .miniGloas => 0x2337#32) := by cases pr <;> decide
  rw [Dec32,h]
  cases pr
  all_goals
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]

theorem decode48 (pr : Profile) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr m 48 (addi 6 6 (match pr with | .mainPhase => 328 | .mainAltair => 328 | .mainBellatrix => 328 | .mainElectra => 328 | .mainGloas => 328 | .miniPhase => 2888 | .miniAltair => 2888 | .miniBellatrix => 2888 | .miniElectra => 2888 | .miniGloas => 2888)) := by
  have h : word pr 48 = (match pr with | .mainPhase => 0x14830313#32 | .mainAltair => 0x14830313#32 | .mainBellatrix => 0x14830313#32 | .mainElectra => 0x14830313#32 | .mainGloas => 0x14830313#32 | .miniPhase => 0xb4830313#32 | .miniAltair => 0xb4830313#32 | .miniBellatrix => 0xb4830313#32 | .miniElectra => 0xb4830313#32 | .miniGloas => 0xb4830313#32) := by cases pr <;> decide
  rw [Dec32,h]
  cases pr
  all_goals
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]

theorem decode52 (pr : Profile) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr m 52 (alu 6 10 6 .ADD) := by
  have h : word pr 52 = 0x650333#32 := by cases pr <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]

theorem decode56 (pr : Profile) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr m 56 (readAt 7 6 0) := by
  have h : word pr 56 = 0x33383#32 := by cases pr <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]

end Lantern.Proofs.RISCV64.AddValidatorToRegistry

import LanternProofs.RISCV64.GetValidatorsSweepWithdrawals.Program

noncomputable section
namespace Lantern.Proofs.RISCV64.GetValidatorsSweepWithdrawals

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.GetValidatorsSweepWithdrawals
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

theorem decode60 (pr : Mode) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr m 60 (addi 6 6 296) := by
  have h : word pr 60 = 0x12830313#32 := by cases pr <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]

theorem decode64 (pr : Mode) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr m 64 (alu 6 10 6 .ADD) := by
  have h : word pr 64 = 0x650333#32 := by cases pr <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]

theorem decode68 (pr : Mode) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr m 68 (high 15 (if pr.preset = .mainnet then 668 else 3)) := by
  have h : word pr 68 = (if pr.preset = .mainnet then 0x29c7b7#32 else 0x37b7#32) := by cases pr <;> decide
  rw [Dec32,h]
  cases pr
  all_goals
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]

theorem decode72 (pr : Mode) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr m 72 (addi 15 15 (match pr with | .legacy => 624 | .modern => 624 | .gloas => 640 | .legacyMin => 2160 | .modernMin => 2160 | .gloasMin => 2176)) := by
  have h : word pr 72 = (match pr with | .legacy => 0x27078793#32 | .modern => 0x27078793#32 | .gloas => 0x28078793#32 | .legacyMin => 0x87078793#32 | .modernMin => 0x87078793#32 | .gloasMin => 0x88078793#32) := by cases pr <;> decide
  rw [Dec32,h]
  cases pr
  all_goals
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]

theorem decode76 (pr : Mode) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr m 76 (alu 15 10 15 .ADD) := by
  have h : word pr 76 = 0xf507b3#32 := by cases pr <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]

end Lantern.Proofs.RISCV64.GetValidatorsSweepWithdrawals

import LanternProofs.RISCV64.lantern_node_body_item.Execution

namespace Lantern.Proofs.RISCV64.lantern_node_body_item

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Proofs.RISCV64.lantern_node_pending (addi)
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

private theorem run_extM_ok (m : SailMachine) (b : ScalarBoard m) :
    (currentlyEnabled .Ext_M).run m = .ok true m := by
  rw [currentlyEnabled.eq_def]
  simp [hartSupports, run_map, run_andM, run_readRegister m b.misa] <;> rfl

private theorem decode_01053283 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x01053283#32).run m = .ok (load 5 16) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_00853303 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00853303#32).run m = .ok (load 6 8) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_0b800393 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0b800393#32).run m = .ok (addi 7 0 184) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_1a72ec63 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x1a72ec63#32).run m = .ok (branch 5 7 440 .BLTU) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_00650e33 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00650e33#32).run m = .ok (alu 28 10 6 .ADD) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_000e6383 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x000e6383#32).run m = .ok (lwu 7 28 0) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_1a72e663 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x1a72e663#32).run m = .ok (branch 5 7 428 .BLTU) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_407282b3 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x407282b3#32).run m = .ok (alu 5 5 7 .SUB) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_05800e13 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x05800e13#32).run m = .ok (addi 28 0 88) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_1bc2e063 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x1bc2e063#32).run m = .ok (branch 5 28 416 .BLTU) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_00730333 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00730333#32).run m = .ok (alu 6 6 7 .ADD) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_050e4383 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x050e4383#32).run m = .ok (lbu 7 28 80) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_051e4f83 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x051e4f83#32).run m = .ok (lbu 31 28 81) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_008f9f93 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x008f9f93#32).run m = .ok (shift 31 31 8 .SLLI) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_01f3e3b3 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x01f3e3b3#32).run m = .ok (alu 7 7 31 .OR) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_052e4f83 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x052e4f83#32).run m = .ok (lbu 31 28 82) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_010f9f93 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x010f9f93#32).run m = .ok (shift 31 31 16 .SLLI) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_053e4f83 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x053e4f83#32).run m = .ok (lbu 31 28 83) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_018f9f93 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x018f9f93#32).run m = .ok (shift 31 31 24 .SLLI) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_1672e663 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x1672e663#32).run m = .ok (branch 5 7 364 .BLTU) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_0d800e13 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0d800e13#32).run m = .ok (addi 28 0 216) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_15c2ee63 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x15c2ee63#32).run m = .ok (branch 5 28 348 .BLTU) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_0005be83 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0005be83#32).run m = .ok (queryWord 29 0) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_01de0e33 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x01de0e33#32).run m = .ok (alu 28 28 29 .ADD) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_0cce4f03 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0cce4f03#32).run m = .ok (lbu 30 28 204) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_0cde4f83 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0cde4f83#32).run m = .ok (lbu 31 28 205) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_01ff6f33 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x01ff6f33#32).run m = .ok (alu 30 30 31 .OR) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_0cee4f83 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0cee4f83#32).run m = .ok (lbu 31 28 206) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_0cfe4f83 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0cfe4f83#32).run m = .ok (lbu 31 28 207) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_0d0e4383 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0d0e4383#32).run m = .ok (lbu 7 28 208) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_0d1e4f83 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0d1e4f83#32).run m = .ok (lbu 31 28 209) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_0d2e4f83 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0d2e4f83#32).run m = .ok (lbu 31 28 210) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_0d3e4f83 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0d3e4f83#32).run m = .ok (lbu 31 28 211) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_0fe3ee63 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0fe3ee63#32).run m = .ok (branch 7 30 252 .BLTU) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_0e72ec63 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0e72ec63#32).run m = .ok (branch 5 7 248 .BLTU) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_41e382b3 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x41e382b3#32).run m = .ok (alu 5 7 30 .SUB) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_01e30333 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x01e30333#32).run m = .ok (alu 6 6 30 .ADD) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_0c028663 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0c028663#32).run m = .ok (branch 5 0 204 .BEQ) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_00400393 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00400393#32).run m = .ok (addi 7 0 4) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_0e72e263 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0e72e263#32).run m = .ok (branch 5 7 228 .BLTU) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_000e4383 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x000e4383#32).run m = .ok (lbu 7 28 0) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_001e4f83 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x001e4f83#32).run m = .ok (lbu 31 28 1) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_002e4f83 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x002e4f83#32).run m = .ok (lbu 31 28 2) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_003e4f83 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x003e4f83#32).run m = .ok (lbu 31 28 3) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_0a72ea63 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0a72ea63#32).run m = .ok (branch 5 7 180 .BLTU) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_0023df13 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0023df13#32).run m = .ok (shift 30 7 2 .SRLI) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_0a0f0663 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0a0f0663#32).run m = .ok (branch 30 0 172 .BEQ) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_002f1e93 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x002f1e93#32).run m = .ok (shift 29 30 2 .SLLI) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_0a7ee263 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0a7ee263#32).run m = .ok (branch 29 7 164 .BLTU) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_0085be83 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0085be83#32).run m = .ok (queryWord 29 8) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_09eef063 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x09eef063#32).run m = .ok (branch 29 30 128 .BGEU) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_002e9393 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x002e9393#32).run m = .ok (shift 7 29 2 .SLLI) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_007e0e33 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x007e0e33#32).run m = .ok (alu 28 28 7 .ADD) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_001e8e93 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x001e8e93#32).run m = .ok (addi 29 29 1) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_00028693 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00028693#32).run m = .ok (addi 13 5 0) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_03eef663 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x03eef663#32).run m = .ok (branch 29 30 44 .BGEU) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_004e4683 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x004e4683#32).run m = .ok (lbu 13 28 4) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_005e4f83 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x005e4f83#32).run m = .ok (lbu 31 28 5) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_01f6e6b3 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x01f6e6b3#32).run m = .ok (alu 13 13 31 .OR) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_006e4f83 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x006e4f83#32).run m = .ok (lbu 31 28 6) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_007e4f83 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x007e4f83#32).run m = .ok (lbu 31 28 7) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_0276ea63 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0276ea63#32).run m = .ok (branch 13 7 52 .BLTU) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_02d2e863 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x02d2e863#32).run m = .ok (branch 5 13 48 .BLTU) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_407682b3 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x407682b3#32).run m = .ok (alu 5 13 7 .SUB) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_00000863 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00000863#32).run m = .ok (branch 0 0 16 .BEQ) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_00000f13 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00000f13#32).run m = .ok (addi 30 0 0) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_00000313 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00000313#32).run m = .ok (addi 6 0 0) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_00000293 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00000293#32).run m = .ok (addi 5 0 0) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_01e63023 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x01e63023#32).run m = .ok (store 30 0) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_00663423 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00663423#32).run m = .ok (store 6 8) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_00563823 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00563823#32).run m = .ok (store 5 16) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_00000513 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00000513#32).run m = .ok (addi 10 0 0) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_00008067 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00008067#32).run m = .ok (returnInst) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_fff00513 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0xfff00513#32).run m = .ok (addi 10 0 4095) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

theorem decodeAt (p : Preset) (m : SailMachine) (b : ScalarBoard m) (i : Fin 115) :
    (ext_decode (word p (4 * (i.val : Nat)))).run m = .ok (atIns p i.val) m := by
  rw [wordEncoding]
  have hi := i.isLt
  by_cases h0 : i.val < 16
  · have choices : i.val = 0 ∨
        i.val = 1 ∨
        i.val = 2 ∨
        i.val = 3 ∨
        i.val = 4 ∨
        i.val = 5 ∨
        i.val = 6 ∨
        i.val = 7 ∨
        i.val = 8 ∨
        i.val = 9 ∨
        i.val = 10 ∨
        i.val = 11 ∨
        i.val = 12 ∨
        i.val = 13 ∨
        i.val = 14 ∨
        i.val = 15 := by omega
    rcases choices with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · rw [h]; exact decode_01053283 m b
    · rw [h]; exact decode_00853303 m b
    · rw [h]; exact decode_0b800393 m b
    · rw [h]; exact decode_1a72ec63 m b
    · rw [h]; exact decode_00650e33 m b
    · rw [h]; exact decode_000e6383 m b
    · rw [h]; exact decode_1a72e663 m b
    · rw [h]; exact decode_407282b3 m b
    · rw [h]; exact decode_05800e13 m b
    · rw [h]; exact decode_1bc2e063 m b
    · rw [h]; exact decode_00730333 m b
    · rw [h]; exact decode_00650e33 m b
    · rw [h]; exact decode_050e4383 m b
    · rw [h]; exact decode_051e4f83 m b
    · rw [h]; exact decode_008f9f93 m b
    · rw [h]; exact decode_01f3e3b3 m b
  by_cases h16 : i.val < 32
  · have choices : i.val = 16 ∨
        i.val = 17 ∨
        i.val = 18 ∨
        i.val = 19 ∨
        i.val = 20 ∨
        i.val = 21 ∨
        i.val = 22 ∨
        i.val = 23 ∨
        i.val = 24 ∨
        i.val = 25 ∨
        i.val = 26 ∨
        i.val = 27 ∨
        i.val = 28 ∨
        i.val = 29 ∨
        i.val = 30 ∨
        i.val = 31 := by omega
    rcases choices with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · rw [h]; exact decode_052e4f83 m b
    · rw [h]; exact decode_010f9f93 m b
    · rw [h]; exact decode_01f3e3b3 m b
    · rw [h]; exact decode_053e4f83 m b
    · rw [h]; exact decode_018f9f93 m b
    · rw [h]; exact decode_01f3e3b3 m b
    · rw [h]; exact decode_1672e663 m b
    · rw [h]; exact decode_00730333 m b
    · rw [h]; exact decode_407282b3 m b
    · rw [h]; exact decode_0d800e13 m b
    · rw [h]; exact decode_15c2ee63 m b
    · rw [h]; exact decode_0005be83 m b
    · rw [h]; exact decode_00650e33 m b
    · rw [h]; exact decode_01de0e33 m b
    · rw [h]; exact decode_0cce4f03 m b
    · rw [h]; exact decode_0cde4f83 m b
  by_cases h32 : i.val < 48
  · have choices : i.val = 32 ∨
        i.val = 33 ∨
        i.val = 34 ∨
        i.val = 35 ∨
        i.val = 36 ∨
        i.val = 37 ∨
        i.val = 38 ∨
        i.val = 39 ∨
        i.val = 40 ∨
        i.val = 41 ∨
        i.val = 42 ∨
        i.val = 43 ∨
        i.val = 44 ∨
        i.val = 45 ∨
        i.val = 46 ∨
        i.val = 47 := by omega
    rcases choices with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · rw [h]; exact decode_008f9f93 m b
    · rw [h]; exact decode_01ff6f33 m b
    · rw [h]; exact decode_0cee4f83 m b
    · rw [h]; exact decode_010f9f93 m b
    · rw [h]; exact decode_01ff6f33 m b
    · rw [h]; exact decode_0cfe4f83 m b
    · rw [h]; exact decode_018f9f93 m b
    · rw [h]; exact decode_01ff6f33 m b
    · rw [h]; exact decode_0d0e4383 m b
    · rw [h]; exact decode_0d1e4f83 m b
    · rw [h]; exact decode_008f9f93 m b
    · rw [h]; exact decode_01f3e3b3 m b
    · rw [h]; exact decode_0d2e4f83 m b
    · rw [h]; exact decode_010f9f93 m b
    · rw [h]; exact decode_01f3e3b3 m b
    · rw [h]; exact decode_0d3e4f83 m b
  by_cases h48 : i.val < 64
  · have choices : i.val = 48 ∨
        i.val = 49 ∨
        i.val = 50 ∨
        i.val = 51 ∨
        i.val = 52 ∨
        i.val = 53 ∨
        i.val = 54 ∨
        i.val = 55 ∨
        i.val = 56 ∨
        i.val = 57 ∨
        i.val = 58 ∨
        i.val = 59 ∨
        i.val = 60 ∨
        i.val = 61 ∨
        i.val = 62 ∨
        i.val = 63 := by omega
    rcases choices with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · rw [h]; exact decode_018f9f93 m b
    · rw [h]; exact decode_01f3e3b3 m b
    · rw [h]; exact decode_0fe3ee63 m b
    · rw [h]; exact decode_0e72ec63 m b
    · rw [h]; exact decode_41e382b3 m b
    · rw [h]; exact decode_01e30333 m b
    · rw [h]; exact decode_0c028663 m b
    · rw [h]; exact decode_00400393 m b
    · rw [h]; exact decode_0e72e263 m b
    · rw [h]; exact decode_00650e33 m b
    · rw [h]; exact decode_000e4383 m b
    · rw [h]; exact decode_001e4f83 m b
    · rw [h]; exact decode_008f9f93 m b
    · rw [h]; exact decode_01f3e3b3 m b
    · rw [h]; exact decode_002e4f83 m b
    · rw [h]; exact decode_010f9f93 m b
  by_cases h64 : i.val < 80
  · have choices : i.val = 64 ∨
        i.val = 65 ∨
        i.val = 66 ∨
        i.val = 67 ∨
        i.val = 68 ∨
        i.val = 69 ∨
        i.val = 70 ∨
        i.val = 71 ∨
        i.val = 72 ∨
        i.val = 73 ∨
        i.val = 74 ∨
        i.val = 75 ∨
        i.val = 76 ∨
        i.val = 77 ∨
        i.val = 78 ∨
        i.val = 79 := by omega
    rcases choices with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · rw [h]; exact decode_01f3e3b3 m b
    · rw [h]; exact decode_003e4f83 m b
    · rw [h]; exact decode_018f9f93 m b
    · rw [h]; exact decode_01f3e3b3 m b
    · rw [h]; exact decode_0a72ea63 m b
    · rw [h]; exact decode_0023df13 m b
    · rw [h]; exact decode_0a0f0663 m b
    · rw [h]; exact decode_002f1e93 m b
    · rw [h]; exact decode_0a7ee263 m b
    · rw [h]; exact decode_0085be83 m b
    · rw [h]; exact decode_09eef063 m b
    · rw [h]; exact decode_002e9393 m b
    · rw [h]; exact decode_007e0e33 m b
    · rw [h]; exact decode_000e4383 m b
    · rw [h]; exact decode_001e4f83 m b
    · rw [h]; exact decode_008f9f93 m b
  by_cases h80 : i.val < 96
  · have choices : i.val = 80 ∨
        i.val = 81 ∨
        i.val = 82 ∨
        i.val = 83 ∨
        i.val = 84 ∨
        i.val = 85 ∨
        i.val = 86 ∨
        i.val = 87 ∨
        i.val = 88 ∨
        i.val = 89 ∨
        i.val = 90 ∨
        i.val = 91 ∨
        i.val = 92 ∨
        i.val = 93 ∨
        i.val = 94 ∨
        i.val = 95 := by omega
    rcases choices with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · rw [h]; exact decode_01f3e3b3 m b
    · rw [h]; exact decode_002e4f83 m b
    · rw [h]; exact decode_010f9f93 m b
    · rw [h]; exact decode_01f3e3b3 m b
    · rw [h]; exact decode_003e4f83 m b
    · rw [h]; exact decode_018f9f93 m b
    · rw [h]; exact decode_01f3e3b3 m b
    · rw [h]; exact decode_001e8e93 m b
    · rw [h]; exact decode_00028693 m b
    · rw [h]; exact decode_03eef663 m b
    · rw [h]; exact decode_004e4683 m b
    · rw [h]; exact decode_005e4f83 m b
    · rw [h]; exact decode_008f9f93 m b
    · rw [h]; exact decode_01f6e6b3 m b
    · rw [h]; exact decode_006e4f83 m b
    · rw [h]; exact decode_010f9f93 m b
  by_cases h96 : i.val < 112
  · have choices : i.val = 96 ∨
        i.val = 97 ∨
        i.val = 98 ∨
        i.val = 99 ∨
        i.val = 100 ∨
        i.val = 101 ∨
        i.val = 102 ∨
        i.val = 103 ∨
        i.val = 104 ∨
        i.val = 105 ∨
        i.val = 106 ∨
        i.val = 107 ∨
        i.val = 108 ∨
        i.val = 109 ∨
        i.val = 110 ∨
        i.val = 111 := by omega
    rcases choices with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · rw [h]; exact decode_01f6e6b3 m b
    · rw [h]; exact decode_007e4f83 m b
    · rw [h]; exact decode_018f9f93 m b
    · rw [h]; exact decode_01f6e6b3 m b
    · rw [h]; exact decode_0276ea63 m b
    · rw [h]; exact decode_02d2e863 m b
    · rw [h]; exact decode_00730333 m b
    · rw [h]; exact decode_407682b3 m b
    · rw [h]; exact decode_00000863 m b
    · rw [h]; exact decode_00000f13 m b
    · rw [h]; exact decode_00000313 m b
    · rw [h]; exact decode_00000293 m b
    · rw [h]; exact decode_01e63023 m b
    · rw [h]; exact decode_00663423 m b
    · rw [h]; exact decode_00563823 m b
    · rw [h]; exact decode_00000513 m b
  by_cases h112 : i.val < 115
  · have choices : i.val = 112 ∨
        i.val = 113 ∨
        i.val = 114 := by omega
    rcases choices with h | h | h
    · rw [h]; exact decode_00008067 m b
    · rw [h]; exact decode_fff00513 m b
    · rw [h]; exact decode_00008067 m b
  omega

variable {preset : Preset}

theorem loaded_read2 {m : Lantern.Reference.Memory} {base : Addr}
    (h : (∀ i < 460, m (base + addr i) = linkedByte preset i)) {off : Nat} (ho : off + 2 ≤ 460) :
    readValue m (base + addr off) 2 = half preset off := by
  simp only [readValue, halfAt]
  rw [BitVec.add_assoc, ← show addr 1 = 1#64 by rfl, ← BitVec.ofNat_add, h _ (by omega), h _ (by omega)]

theorem loaded_read4 {m : Lantern.Reference.Memory} {base : Addr}
    (h : (∀ i < 460, m (base + addr i) = linkedByte preset i)) {off : Nat} (ho : off + 4 ≤ 460) :
    readValue m (base + addr off) 4 = word preset off := by
  simp only [readValue_four, read32Mem, wordAt]
  have eq (j : Nat) : base + addr off + addr j = base + addr (off + j) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [eq 1, eq 2, eq 3, h _ (by omega), h _ (by omega), h _ (by omega), h _ (by omega)]

variable {canRead : Addr → Nat → Bool}

theorem pcNat {base : Addr} {m : Lantern.Reference.Memory}
    (h : Placed preset canRead base m) {off : Nat} (ho : off < 460) :
    (base + addr off).toNat = base.toNat + off := by
  have hno := h.window.noWrap
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega)]

theorem bytePermissions {a : Addr} {n : Nat}
    (h : ∀ j < n, canRead (a + addr j) 1 = true) : canReadSpan canRead a n = true := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    simp only [canReadSpan, Bool.and_eq_true]
    refine ⟨?_, ih ?_⟩
    · have hz := h 0 (by omega)
      simpa only [show addr 0 = 0#64 from rfl, BitVec.add_zero] using hz
    · intro j hj
      rw [BitVec.add_assoc, ← show addr 1 = 1#64 by rfl, ← BitVec.ofNat_add]
      exact h (1 + j) (by omega)

theorem fetchSpan {base : Addr} {m : Lantern.Reference.Memory}
    (h : Placed preset canRead base m) {off n : Nat} (hn : off + n ≤ 460) :
    canReadSpan canRead (base + addr off) n = true := by
  apply bytePermissions
  intro j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h.mapped _ (by unfold Within; rw [pcNat h (by omega)]; omega)

theorem step32 {base : Addr} {s : CPU} {m m' : SailMachine}
    (agree : StateAgrees canRead m s) (b : ScalarBoard m)
    (hpl : Placed preset canRead base s.mem) (off : Nat) (he : off % 2 = 0) (hr : off + 4 ≤ 460)
    (hpc : s.pc = base + addr off)
    (i : instruction) (wide : isRVC (half preset off) = false) (decode : (ext_decode (word preset off)).run m = .ok i m)
    (retire : (retireScalar 4 i).run m = .ok true m') :
    stepScalar.run m = .ok (some i) m' := by
  have hpcNat : s.pc.toNat = base.toNat + off := hpc ▸ pcNat hpl (by omega)
  have hpc2 : s.pc.toNat % 2 = 0 := by rw [hpcNat]; have hb := hpl.aligned; omega
  have win4 : RAMWindow s.pc 4 := hpc ▸ hpl.window.offset hr
  have win2 : RAMWindow s.pc 2 := hpc ▸ hpl.window.offset (by omega)
  have winHi : RAMWindow (s.pc + 2#64) 2 := by
    rw [hpc, BitVec.add_assoc, ← show addr 2 = 2#64 by rfl, ← BitVec.ofNat_add]
    exact hpl.window.offset (k := off + 2) (by omega)
  have hwide : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, loaded_read2 hpl.loaded (by omega), wide]
  exact stepScalar_base m m' s agree b hpc2 win4
    (fun _ => hpc ▸ fetchSpan hpl hr) (fun _ => hpc ▸ fetchSpan hpl (by omega))
    (fun _ => by rw [hpc, BitVec.add_assoc, ← show addr 2 = 2#64 by rfl, ← BitVec.ofNat_add]; exact fetchSpan hpl (by omega))
    _ (hpc ▸ loaded_read4 hpl.loaded hr) hwide i decode retire

end Lantern.Proofs.RISCV64.lantern_node_body_item

import LanternProofs.RISCV64.lantern_e1_abi_check.Execution

namespace Lantern.Proofs.RISCV64.lantern_e1_abi_check

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Proofs.RISCV64.lantern_node_pending (addi)
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 15000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

private theorem run_extM_ok (m : SailMachine) (b : ScalarBoard m) :
    (currentlyEnabled .Ext_M).run m = .ok true m := by
  rw [currentlyEnabled.eq_def]
  simp [hartSupports, run_map, run_andM, run_readRegister m b.misa] <;> rfl

private theorem decode_00000393 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00000393#32).run m = .ok (addi 7 0 0) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_00053283 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00053283#32).run m = .ok (load 5 0) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_0053e3b3 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0053e3b3#32).run m = .ok (alu 7 7 5 .OR) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_00853283 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00853283#32).run m = .ok (load 5 8) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_01053283 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x01053283#32).run m = .ok (load 5 16) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_01853283 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x01853283#32).run m = .ok (load 5 24) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_0a000313 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0a000313#32).run m = .ok (addi 6 0 160) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_00831313 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00831313#32).run m = .ok (shift 6 6 8 .SLLI) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_00030313 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00030313#32).run m = .ok (addi 6 6 0) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_03031313 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x03031313#32).run m = .ok (shift 6 6 48 .SLLI) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_406282b3 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x406282b3#32).run m = .ok (alu 5 5 6 .SUB) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_02053283 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x02053283#32).run m = .ok (load 5 32) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_02853283 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x02853283#32).run m = .ok (load 5 40) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_03053283 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x03053283#32).run m = .ok (load 5 48) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_03853283 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x03853283#32).run m = .ok (load 5 56) m := by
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

private theorem decode_00130313 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00130313#32).run m = .ok (addi 6 6 1) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_04053283 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x04053283#32).run m = .ok (load 5 64) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_04853283 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x04853283#32).run m = .ok (load 5 72) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_05053283 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x05053283#32).run m = .ok (load 5 80) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_05853283 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x05853283#32).run m = .ok (load 5 88) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_04000313 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x04000313#32).run m = .ok (addi 6 0 64) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_06053283 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x06053283#32).run m = .ok (load 5 96) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_06853283 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x06853283#32).run m = .ok (load 5 104) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_07053283 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x07053283#32).run m = .ok (load 5 112) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_07853283 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x07853283#32).run m = .ok (load 5 120) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_08000313 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x08000313#32).run m = .ok (addi 6 0 128) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_08053283 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x08053283#32).run m = .ok (load 5 128) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_08853283 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x08853283#32).run m = .ok (load 5 136) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_09053283 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x09053283#32).run m = .ok (load 5 144) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_09853283 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x09853283#32).run m = .ok (load 5 152) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_00230313 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00230313#32).run m = .ok (addi 6 6 2) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_0a053283 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0a053283#32).run m = .ok (load 5 160) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_0a853283 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0a853283#32).run m = .ok (load 5 168) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_0b053283 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0b053283#32).run m = .ok (load 5 176) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_0b853283 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0b853283#32).run m = .ok (load 5 184) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_03000313 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x03000313#32).run m = .ok (addi 6 0 48) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_0f053283 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0f053283#32).run m = .ok (load 5 240) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_0f853283 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0f853283#32).run m = .ok (load 5 248) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_10053283 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x10053283#32).run m = .ok (load 5 256) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_10853283 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x10853283#32).run m = .ok (load 5 264) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_11053283 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x11053283#32).run m = .ok (load 5 272) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_11853283 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x11853283#32).run m = .ok (load 5 280) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_02000313 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x02000313#32).run m = .ok (addi 6 0 32) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_14053283 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x14053283#32).run m = .ok (load 5 320) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_14853283 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x14853283#32).run m = .ok (load 5 328) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_15053283 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x15053283#32).run m = .ok (load 5 336) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_15853283 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x15853283#32).run m = .ok (load 5 344) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_00800313 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00800313#32).run m = .ok (addi 6 0 8) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_16853283 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x16853283#32).run m = .ok (load 5 360) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_17053283 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x17053283#32).run m = .ok (load 5 368) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_17853283 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x17853283#32).run m = .ok (load 5 376) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_18053283 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x18053283#32).run m = .ok (load 5 384) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_18853283 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x18853283#32).run m = .ok (load 5 392) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_19053283 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x19053283#32).run m = .ok (load 5 400) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_19853283 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x19853283#32).run m = .ok (load 5 408) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_06000313 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x06000313#32).run m = .ok (addi 6 0 96) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_20053283 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x20053283#32).run m = .ok (load 5 512) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_20853283 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x20853283#32).run m = .ok (load 5 520) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_21053283 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x21053283#32).run m = .ok (load 5 528) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_21853283 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x21853283#32).run m = .ok (load 5 536) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_22853283 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x22853283#32).run m = .ok (load 5 552) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_23053283 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x23053283#32).run m = .ok (load 5 560) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_23853283 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x23853283#32).run m = .ok (load 5 568) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_00039463 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00039463#32).run m = .ok (branch 7 0 8 .BNE) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_00100313 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00100313#32).run m = .ok (addi 6 0 1) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_0065b023 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0065b023#32).run m = .ok (store 6 0) m := by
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

set_option maxHeartbeats 12000000 in
theorem decodeAt (m : SailMachine) (b : ScalarBoard m) (i : Fin 153) :
    (ext_decode (word (4 * (i.val : Nat)))).run m = .ok (atIns i.val) m := by
  rw [wordEncoding]
  have hi := i.isLt
  by_cases h0 : i.val < 12
  · have choices : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨ i.val = 6 ∨ i.val = 7 ∨ i.val = 8 ∨ i.val = 9 ∨ i.val = 10 ∨ i.val = 11 := by omega
    rcases choices with h | h | h | h | h | h | h | h | h | h | h | h
    · rw [h]; exact decode_00000393 m b
    · rw [h]; exact decode_00053283 m b
    · rw [h]; exact decode_0053e3b3 m b
    · rw [h]; exact decode_00853283 m b
    · rw [h]; exact decode_0053e3b3 m b
    · rw [h]; exact decode_01053283 m b
    · rw [h]; exact decode_0053e3b3 m b
    · rw [h]; exact decode_01853283 m b
    · rw [h]; exact decode_0a000313 m b
    · rw [h]; exact decode_00831313 m b
    · rw [h]; exact decode_00030313 m b
    · rw [h]; exact decode_03031313 m b
  by_cases h12 : i.val < 24
  · have choices : i.val = 12 ∨ i.val = 13 ∨ i.val = 14 ∨ i.val = 15 ∨ i.val = 16 ∨ i.val = 17 ∨ i.val = 18 ∨ i.val = 19 ∨ i.val = 20 ∨ i.val = 21 ∨ i.val = 22 ∨ i.val = 23 := by omega
    rcases choices with h | h | h | h | h | h | h | h | h | h | h | h
    · rw [h]; exact decode_406282b3 m b
    · rw [h]; exact decode_0053e3b3 m b
    · rw [h]; exact decode_02053283 m b
    · rw [h]; exact decode_0053e3b3 m b
    · rw [h]; exact decode_02853283 m b
    · rw [h]; exact decode_0053e3b3 m b
    · rw [h]; exact decode_03053283 m b
    · rw [h]; exact decode_0053e3b3 m b
    · rw [h]; exact decode_03853283 m b
    · rw [h]; exact decode_00000313 m b
    · rw [h]; exact decode_00831313 m b
    · rw [h]; exact decode_00130313 m b
  by_cases h24 : i.val < 36
  · have choices : i.val = 24 ∨ i.val = 25 ∨ i.val = 26 ∨ i.val = 27 ∨ i.val = 28 ∨ i.val = 29 ∨ i.val = 30 ∨ i.val = 31 ∨ i.val = 32 ∨ i.val = 33 ∨ i.val = 34 ∨ i.val = 35 := by omega
    rcases choices with h | h | h | h | h | h | h | h | h | h | h | h
    · rw [h]; exact decode_03031313 m b
    · rw [h]; exact decode_406282b3 m b
    · rw [h]; exact decode_0053e3b3 m b
    · rw [h]; exact decode_04053283 m b
    · rw [h]; exact decode_0053e3b3 m b
    · rw [h]; exact decode_04853283 m b
    · rw [h]; exact decode_0053e3b3 m b
    · rw [h]; exact decode_05053283 m b
    · rw [h]; exact decode_0053e3b3 m b
    · rw [h]; exact decode_05853283 m b
    · rw [h]; exact decode_04000313 m b
    · rw [h]; exact decode_00831313 m b
  by_cases h36 : i.val < 48
  · have choices : i.val = 36 ∨ i.val = 37 ∨ i.val = 38 ∨ i.val = 39 ∨ i.val = 40 ∨ i.val = 41 ∨ i.val = 42 ∨ i.val = 43 ∨ i.val = 44 ∨ i.val = 45 ∨ i.val = 46 ∨ i.val = 47 := by omega
    rcases choices with h | h | h | h | h | h | h | h | h | h | h | h
    · rw [h]; exact decode_00130313 m b
    · rw [h]; exact decode_03031313 m b
    · rw [h]; exact decode_406282b3 m b
    · rw [h]; exact decode_0053e3b3 m b
    · rw [h]; exact decode_06053283 m b
    · rw [h]; exact decode_0053e3b3 m b
    · rw [h]; exact decode_06853283 m b
    · rw [h]; exact decode_0053e3b3 m b
    · rw [h]; exact decode_07053283 m b
    · rw [h]; exact decode_0053e3b3 m b
    · rw [h]; exact decode_07853283 m b
    · rw [h]; exact decode_08000313 m b
  by_cases h48 : i.val < 60
  · have choices : i.val = 48 ∨ i.val = 49 ∨ i.val = 50 ∨ i.val = 51 ∨ i.val = 52 ∨ i.val = 53 ∨ i.val = 54 ∨ i.val = 55 ∨ i.val = 56 ∨ i.val = 57 ∨ i.val = 58 ∨ i.val = 59 := by omega
    rcases choices with h | h | h | h | h | h | h | h | h | h | h | h
    · rw [h]; exact decode_00831313 m b
    · rw [h]; exact decode_00130313 m b
    · rw [h]; exact decode_03031313 m b
    · rw [h]; exact decode_406282b3 m b
    · rw [h]; exact decode_0053e3b3 m b
    · rw [h]; exact decode_08053283 m b
    · rw [h]; exact decode_0053e3b3 m b
    · rw [h]; exact decode_08853283 m b
    · rw [h]; exact decode_0053e3b3 m b
    · rw [h]; exact decode_09053283 m b
    · rw [h]; exact decode_0053e3b3 m b
    · rw [h]; exact decode_09853283 m b
  by_cases h60 : i.val < 72
  · have choices : i.val = 60 ∨ i.val = 61 ∨ i.val = 62 ∨ i.val = 63 ∨ i.val = 64 ∨ i.val = 65 ∨ i.val = 66 ∨ i.val = 67 ∨ i.val = 68 ∨ i.val = 69 ∨ i.val = 70 ∨ i.val = 71 := by omega
    rcases choices with h | h | h | h | h | h | h | h | h | h | h | h
    · rw [h]; exact decode_00000313 m b
    · rw [h]; exact decode_00831313 m b
    · rw [h]; exact decode_00230313 m b
    · rw [h]; exact decode_03031313 m b
    · rw [h]; exact decode_406282b3 m b
    · rw [h]; exact decode_0053e3b3 m b
    · rw [h]; exact decode_0a053283 m b
    · rw [h]; exact decode_0053e3b3 m b
    · rw [h]; exact decode_0a853283 m b
    · rw [h]; exact decode_0053e3b3 m b
    · rw [h]; exact decode_0b053283 m b
    · rw [h]; exact decode_0053e3b3 m b
  by_cases h72 : i.val < 84
  · have choices : i.val = 72 ∨ i.val = 73 ∨ i.val = 74 ∨ i.val = 75 ∨ i.val = 76 ∨ i.val = 77 ∨ i.val = 78 ∨ i.val = 79 ∨ i.val = 80 ∨ i.val = 81 ∨ i.val = 82 ∨ i.val = 83 := by omega
    rcases choices with h | h | h | h | h | h | h | h | h | h | h | h
    · rw [h]; exact decode_0b853283 m b
    · rw [h]; exact decode_03000313 m b
    · rw [h]; exact decode_00831313 m b
    · rw [h]; exact decode_00030313 m b
    · rw [h]; exact decode_03031313 m b
    · rw [h]; exact decode_406282b3 m b
    · rw [h]; exact decode_0053e3b3 m b
    · rw [h]; exact decode_0f053283 m b
    · rw [h]; exact decode_0053e3b3 m b
    · rw [h]; exact decode_0f853283 m b
    · rw [h]; exact decode_0053e3b3 m b
    · rw [h]; exact decode_10053283 m b
  by_cases h84 : i.val < 96
  · have choices : i.val = 84 ∨ i.val = 85 ∨ i.val = 86 ∨ i.val = 87 ∨ i.val = 88 ∨ i.val = 89 ∨ i.val = 90 ∨ i.val = 91 ∨ i.val = 92 ∨ i.val = 93 ∨ i.val = 94 ∨ i.val = 95 := by omega
    rcases choices with h | h | h | h | h | h | h | h | h | h | h | h
    · rw [h]; exact decode_0053e3b3 m b
    · rw [h]; exact decode_10853283 m b
    · rw [h]; exact decode_0053e3b3 m b
    · rw [h]; exact decode_11053283 m b
    · rw [h]; exact decode_0053e3b3 m b
    · rw [h]; exact decode_11853283 m b
    · rw [h]; exact decode_02000313 m b
    · rw [h]; exact decode_00831313 m b
    · rw [h]; exact decode_00030313 m b
    · rw [h]; exact decode_03031313 m b
    · rw [h]; exact decode_406282b3 m b
    · rw [h]; exact decode_0053e3b3 m b
  by_cases h96 : i.val < 108
  · have choices : i.val = 96 ∨ i.val = 97 ∨ i.val = 98 ∨ i.val = 99 ∨ i.val = 100 ∨ i.val = 101 ∨ i.val = 102 ∨ i.val = 103 ∨ i.val = 104 ∨ i.val = 105 ∨ i.val = 106 ∨ i.val = 107 := by omega
    rcases choices with h | h | h | h | h | h | h | h | h | h | h | h
    · rw [h]; exact decode_14053283 m b
    · rw [h]; exact decode_0053e3b3 m b
    · rw [h]; exact decode_14853283 m b
    · rw [h]; exact decode_0053e3b3 m b
    · rw [h]; exact decode_15053283 m b
    · rw [h]; exact decode_0053e3b3 m b
    · rw [h]; exact decode_15853283 m b
    · rw [h]; exact decode_00800313 m b
    · rw [h]; exact decode_00831313 m b
    · rw [h]; exact decode_00030313 m b
    · rw [h]; exact decode_03031313 m b
    · rw [h]; exact decode_406282b3 m b
  by_cases h108 : i.val < 120
  · have choices : i.val = 108 ∨ i.val = 109 ∨ i.val = 110 ∨ i.val = 111 ∨ i.val = 112 ∨ i.val = 113 ∨ i.val = 114 ∨ i.val = 115 ∨ i.val = 116 ∨ i.val = 117 ∨ i.val = 118 ∨ i.val = 119 := by omega
    rcases choices with h | h | h | h | h | h | h | h | h | h | h | h
    · rw [h]; exact decode_0053e3b3 m b
    · rw [h]; exact decode_16853283 m b
    · rw [h]; exact decode_0053e3b3 m b
    · rw [h]; exact decode_17053283 m b
    · rw [h]; exact decode_0053e3b3 m b
    · rw [h]; exact decode_17853283 m b
    · rw [h]; exact decode_0053e3b3 m b
    · rw [h]; exact decode_18053283 m b
    · rw [h]; exact decode_0053e3b3 m b
    · rw [h]; exact decode_18853283 m b
    · rw [h]; exact decode_0053e3b3 m b
    · rw [h]; exact decode_19053283 m b
  by_cases h120 : i.val < 132
  · have choices : i.val = 120 ∨ i.val = 121 ∨ i.val = 122 ∨ i.val = 123 ∨ i.val = 124 ∨ i.val = 125 ∨ i.val = 126 ∨ i.val = 127 ∨ i.val = 128 ∨ i.val = 129 ∨ i.val = 130 ∨ i.val = 131 := by omega
    rcases choices with h | h | h | h | h | h | h | h | h | h | h | h
    · rw [h]; exact decode_0053e3b3 m b
    · rw [h]; exact decode_19853283 m b
    · rw [h]; exact decode_06000313 m b
    · rw [h]; exact decode_00831313 m b
    · rw [h]; exact decode_00030313 m b
    · rw [h]; exact decode_03031313 m b
    · rw [h]; exact decode_406282b3 m b
    · rw [h]; exact decode_0053e3b3 m b
    · rw [h]; exact decode_20053283 m b
    · rw [h]; exact decode_0053e3b3 m b
    · rw [h]; exact decode_20853283 m b
    · rw [h]; exact decode_0053e3b3 m b
  by_cases h132 : i.val < 144
  · have choices : i.val = 132 ∨ i.val = 133 ∨ i.val = 134 ∨ i.val = 135 ∨ i.val = 136 ∨ i.val = 137 ∨ i.val = 138 ∨ i.val = 139 ∨ i.val = 140 ∨ i.val = 141 ∨ i.val = 142 ∨ i.val = 143 := by omega
    rcases choices with h | h | h | h | h | h | h | h | h | h | h | h
    · rw [h]; exact decode_21053283 m b
    · rw [h]; exact decode_0053e3b3 m b
    · rw [h]; exact decode_21853283 m b
    · rw [h]; exact decode_00800313 m b
    · rw [h]; exact decode_00831313 m b
    · rw [h]; exact decode_00030313 m b
    · rw [h]; exact decode_03031313 m b
    · rw [h]; exact decode_406282b3 m b
    · rw [h]; exact decode_0053e3b3 m b
    · rw [h]; exact decode_22853283 m b
    · rw [h]; exact decode_0053e3b3 m b
    · rw [h]; exact decode_23053283 m b
  have choices : i.val = 144 ∨ i.val = 145 ∨ i.val = 146 ∨ i.val = 147 ∨ i.val = 148 ∨ i.val = 149 ∨ i.val = 150 ∨ i.val = 151 ∨ i.val = 152 := by omega
  rcases choices with h | h | h | h | h | h | h | h | h
  · rw [h]; exact decode_0053e3b3 m b
  · rw [h]; exact decode_23853283 m b
  · rw [h]; exact decode_0053e3b3 m b
  · rw [h]; exact decode_00000313 m b
  · rw [h]; exact decode_00039463 m b
  · rw [h]; exact decode_00100313 m b
  · rw [h]; exact decode_0065b023 m b
  · rw [h]; exact decode_00000513 m b
  · rw [h]; exact decode_00008067 m b

theorem loaded_read2 {m : Lantern.Reference.Memory} {base : Addr}
    (h : (∀ i < 612, m (base + addr i) = linkedByte i)) {off : Nat} (ho : off + 2 ≤ 612) :
    readValue m (base + addr off) 2 = half off := by
  simp only [readValue, halfAt]
  rw [BitVec.add_assoc, ← show addr 1 = 1#64 by rfl, ← BitVec.ofNat_add, h _ (by omega), h _ (by omega)]

theorem loaded_read4 {m : Lantern.Reference.Memory} {base : Addr}
    (h : (∀ i < 612, m (base + addr i) = linkedByte i)) {off : Nat} (ho : off + 4 ≤ 612) :
    readValue m (base + addr off) 4 = word off := by
  simp only [readValue_four, read32Mem, wordAt]
  have eq (j : Nat) : base + addr off + addr j = base + addr (off + j) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [eq 1, eq 2, eq 3, h _ (by omega), h _ (by omega), h _ (by omega), h _ (by omega)]

variable {canRead : Addr → Nat → Bool}

theorem pcNat {base : Addr} {m : Lantern.Reference.Memory}
    (h : Placed canRead base m) {off : Nat} (ho : off < 612) :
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
    (h : Placed canRead base m) {off n : Nat} (hn : off + n ≤ 612) :
    canReadSpan canRead (base + addr off) n = true := by
  apply bytePermissions
  intro j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h.mapped _ (by unfold Within; rw [pcNat h (by omega)]; omega)

theorem step32 {base : Addr} {s : CPU} {m m' : SailMachine}
    (agree : StateAgrees canRead m s) (b : ScalarBoard m)
    (hpl : Placed canRead base s.mem) (off : Nat) (he : off % 2 = 0) (hr : off + 4 ≤ 612)
    (hpc : s.pc = base + addr off)
    (i : instruction) (wide : isRVC (half off) = false) (decode : (ext_decode (word off)).run m = .ok i m)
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

end Lantern.Proofs.RISCV64.lantern_e1_abi_check

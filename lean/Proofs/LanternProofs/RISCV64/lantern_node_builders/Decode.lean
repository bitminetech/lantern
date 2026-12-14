import LanternProofs.RISCV64.lantern_node_builders.Execution

namespace Lantern.Proofs.RISCV64.lantern_node_builders

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Proofs.RISCV64.Helpers Lantern.Proofs.RISCV64.SailData

set_option maxRecDepth 500000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

theorem decode_lui (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode 0x0029c8b7#32).run m = .ok lui m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m board.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

theorem decode_addiMainnet (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode 0x4f888893#32).run m = .ok (addi 17 17 0x4f8) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m board.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

theorem decode_addiMinimal (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode 0x97888893#32).run m = .ok (addi 17 17 0x978) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m board.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

theorem decode_offset (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode 0x0008b283#32).run m = .ok (ldu 5 0) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m board.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

theorem decode_count (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode 0x0088b303#32).run m = .ok (ldu 6 8) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m board.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

theorem decode_storeOffset (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode 0x0055b023#32).run m = .ok (st 5 0) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m board.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

theorem decode_storeCount (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode 0x0065b423#32).run m = .ok (st 6 8) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m board.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

theorem decode_stride (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode 0x06000293#32).run m = .ok (addi 5 0 96) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m board.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

theorem decode_storeStride (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode 0x0055b823#32).run m = .ok (st 5 16) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m board.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

theorem decode_absent (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode 0x04200513#32).run m = .ok (addi 10 0 66) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m board.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

theorem decode_clui (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode_compressed 0x688d#16).run m = .ok clui m := by
  have hne : (regidx.Regidx 17#5 != sp) = true := by simp [sp, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m board.bare, hne]

theorem decode_cadd (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode_compressed 0x98aa#16).run m = .ok cadd m := by
  have hne : (regidx.Regidx 10#5 != zreg) = true := by simp [zreg, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m board.bare, hne]

theorem decode_cli (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode_compressed 0x4501#16).run m = .ok cli m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m board.bare]

theorem decode_cret (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode_compressed 0x8082#16).run m = .ok cret m := by
  have hne : (regidx.Regidx 1#5 != zreg) = true := by simp [zreg, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m board.bare, hne]

end Lantern.Proofs.RISCV64.lantern_node_builders

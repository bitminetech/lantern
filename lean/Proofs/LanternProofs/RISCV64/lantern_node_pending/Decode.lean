import LanternProofs.RISCV64.lantern_node_pending.Execution

namespace Lantern.Proofs.RISCV64.lantern_node_pending

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Proofs.RISCV64.Helpers Lantern.Proofs.RISCV64.SailData

set_option maxRecDepth 500000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

theorem decode_04200513 (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode 0x04200513#32).run m = .ok (addi 10 0 0x42) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m board.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

theorem decode_8082 (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode_compressed 0x8082#16).run m = .ok (cret) m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  have hne : (regidx.Regidx 1#5 != zreg) = true := by simp [zreg, bne_regidx]; decide
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m board.bare, hne]

theorem decode_618c (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode_compressed 0x618c#16).run m = .ok (kindLoad) m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m board.bare]

theorem decode_c991 (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode_compressed 0xc991#16).run m = .ok (zeroBranch 10) m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m board.bare]

theorem decode_4285 (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode_compressed 0x4285#16).run m = .ok (cli 5 1) m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m board.bare]

theorem decode_00558f63 (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode 0x00558f63#32).run m = .ok (equalBranch 30) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m board.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

theorem decode_4289 (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode_compressed 0x4289#16).run m = .ok (cli 5 2) m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m board.bare]

theorem decode_02558263 (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode 0x02558263#32).run m = .ok (equalBranch 36) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m board.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

theorem decode_0029c337 (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode 0x0029c337#32).run m = .ok (lui 0x29c) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m board.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

theorem decode_2b830313 (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode 0x2b830313#32).run m = .ok (addi 6 6 0x2b8) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m board.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

theorem decode_0c000e13 (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode 0x0c000e13#32).run m = .ok (addi 28 0 0xc0) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m board.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

theorem decode_a821 (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode_compressed 0xa821#16).run m = .ok (jump 12) m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m board.bare]

theorem decode_2c830313 (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode 0x2c830313#32).run m = .ok (addi 6 6 0x2c8) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m board.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

theorem decode_4e61 (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode_compressed 0x4e61#16).run m = .ok (cli 28 24) m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m board.bare]

theorem decode_a031 (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode_compressed 0xa031#16).run m = .ok (jump 6) m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m board.bare]

theorem decode_2d830313 (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode 0x2d830313#32).run m = .ok (addi 6 6 0x2d8) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m board.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

theorem decode_4e41 (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode_compressed 0x4e41#16).run m = .ok (cli 28 16) m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m board.bare]

theorem decode_006508b3 (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode 0x006508b3#32).run m = .ok (descriptor) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m board.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

theorem decode_0008b303 (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode 0x0008b303#32).run m = .ok (ldu 6 0) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m board.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

theorem decode_0088b383 (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode 0x0088b383#32).run m = .ok (ldu 7 8) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m board.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

theorem decode_00663023 (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode 0x00663023#32).run m = .ok (st 6 0) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m board.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

theorem decode_00763423 (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode 0x00763423#32).run m = .ok (st 7 8) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m board.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

theorem decode_01c63823 (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode 0x01c63823#32).run m = .ok (st 28 16) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m board.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

theorem decode_4501 (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode_compressed 0x4501#16).run m = .ok (cli 10 0) m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m board.bare]

theorem decode_c185 (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode_compressed 0xc185#16).run m = .ok (zeroBranch 16) m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m board.bare]

theorem decode_02558563 (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode 0x02558563#32).run m = .ok (equalBranch 42) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m board.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

theorem decode_02558863 (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode 0x02558863#32).run m = .ok (equalBranch 48) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m board.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

theorem decode_428d (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode_compressed 0x428d#16).run m = .ok (cli 5 3) m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m board.bare]

theorem decode_02558b63 (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode 0x02558b63#32).run m = .ok (equalBranch 54) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m board.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

theorem decode_4291 (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode_compressed 0x4291#16).run m = .ok (cli 5 4) m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m board.bare]

theorem decode_04558163 (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode 0x04558163#32).run m = .ok (equalBranch 66) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m board.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

theorem decode_a825 (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode_compressed 0xa825#16).run m = .ok (jump 28) m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m board.bare]

theorem decode_a035 (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode_compressed 0xa035#16).run m = .ok (jump 22) m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m board.bare]

theorem decode_2e830313 (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode 0x2e830313#32).run m = .ok (addi 6 6 0x2e8) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m board.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

theorem decode_a005 (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode_compressed 0xa005#16).run m = .ok (jump 16) m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m board.bare]

theorem decode_0029d337 (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode 0x0029d337#32).run m = .ok (lui 0x29d) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m board.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

theorem decode_91030313 (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode 0x91030313#32).run m = .ok (addi 6 6 0x910) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m board.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

theorem decode_04000393 (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode 0x04000393#32).run m = .ok (addi 7 0 0x40) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m board.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

theorem decode_03800e13 (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode 0x03800e13#32).run m = .ok (addi 28 0 0x38) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m board.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

theorem decode_a829 (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode_compressed 0xa829#16).run m = .ok (jump 13) m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m board.bare]

theorem decode_71030313 (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode 0x71030313#32).run m = .ok (addi 6 6 0x710) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m board.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

theorem decode_02800e13 (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode 0x02800e13#32).run m = .ok (addi 28 0 0x28) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m board.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

theorem decode_00558e63 (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode 0x00558e63#32).run m = .ok (equalBranch 28) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m board.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

theorem decode_02558063 (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode 0x02558063#32).run m = .ok (equalBranch 32) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m board.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

theorem decode_630d (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode_compressed 0x630d#16).run m = .ok (clui 3) m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  have hne : (regidx.Regidx 6#5 != sp) = true := by simp [sp, bne_regidx]; decide
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m board.bare, hne]

theorem decode_8b830313 (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode 0x8b830313#32).run m = .ok (addi 6 6 0x8b8) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m board.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

theorem decode_a811 (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode_compressed 0xa811#16).run m = .ok (jump 10) m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m board.bare]

theorem decode_8c830313 (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode 0x8c830313#32).run m = .ok (addi 6 6 0x8c8) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m board.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

theorem decode_a029 (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode_compressed 0xa029#16).run m = .ok (jump 5) m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m board.bare]

theorem decode_8d830313 (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode 0x8d830313#32).run m = .ok (addi 6 6 0x8d8) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m board.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

theorem decode_02558463 (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode 0x02558463#32).run m = .ok (equalBranch 40) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m board.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

theorem decode_02558663 (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode 0x02558663#32).run m = .ok (equalBranch 44) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m board.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

theorem decode_02558c63 (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode 0x02558c63#32).run m = .ok (equalBranch 56) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m board.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

theorem decode_a03d (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode_compressed 0xa03d#16).run m = .ok (jump 23) m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m board.bare]

theorem decode_a015 (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode_compressed 0xa015#16).run m = .ok (jump 18) m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m board.bare]

theorem decode_8e830313 (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode 0x8e830313#32).run m = .ok (addi 6 6 0x8e8) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m board.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

theorem decode_99830313 (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode 0x99830313#32).run m = .ok (addi 6 6 0x998) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m board.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

theorem decode_43c1 (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode_compressed 0x43c1#16).run m = .ok (cli 7 16) m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m board.bare]

theorem decode_d1830313 (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode 0xd1830313#32).run m = .ok (addi 6 6 0xd18) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m board.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

end Lantern.Proofs.RISCV64.lantern_node_pending

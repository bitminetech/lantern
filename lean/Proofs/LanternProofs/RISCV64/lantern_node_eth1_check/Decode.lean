import LanternProofs.RISCV64.lantern_node_eth1_check.Execution

namespace Lantern.Proofs.RISCV64.lantern_node_eth1_check

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Proofs.RISCV64.Helpers Lantern.Proofs.RISCV64.SailData

set_option maxRecDepth 500000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

theorem decode_711d (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode_compressed 0x711d#16).run m = .ok (alloc) m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg, sp, zero_extend,
    Sail.BitVec.zeroExtend, Functions.xlen, run_zca_ok m board.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]

theorem decode_e006 (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode_compressed 0xe006#16).run m = .ok (spStore 0 1) m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg, sp, zero_extend,
    Sail.BitVec.zeroExtend, Functions.xlen, run_zca_ok m board.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]

theorem decode_e426 (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode_compressed 0xe426#16).run m = .ok (spStore 1 9) m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg, sp, zero_extend,
    Sail.BitVec.zeroExtend, Functions.xlen, run_zca_ok m board.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]

theorem decode_e84a (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode_compressed 0xe84a#16).run m = .ok (spStore 2 18) m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg, sp, zero_extend,
    Sail.BitVec.zeroExtend, Functions.xlen, run_zca_ok m board.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]

theorem decode_ec4e (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode_compressed 0xec4e#16).run m = .ok (spStore 3 19) m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg, sp, zero_extend,
    Sail.BitVec.zeroExtend, Functions.xlen, run_zca_ok m board.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]

theorem decode_f052 (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode_compressed 0xf052#16).run m = .ok (spStore 4 20) m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg, sp, zero_extend,
    Sail.BitVec.zeroExtend, Functions.xlen, run_zca_ok m board.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]

theorem decode_f456 (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode_compressed 0xf456#16).run m = .ok (spStore 5 21) m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg, sp, zero_extend,
    Sail.BitVec.zeroExtend, Functions.xlen, run_zca_ok m board.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]

theorem decode_f85a (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode_compressed 0xf85a#16).run m = .ok (spStore 6 22) m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg, sp, zero_extend,
    Sail.BitVec.zeroExtend, Functions.xlen, run_zca_ok m board.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]

theorem decode_fc5e (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode_compressed 0xfc5e#16).run m = .ok (spStore 7 23) m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg, sp, zero_extend,
    Sail.BitVec.zeroExtend, Functions.xlen, run_zca_ok m board.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]

theorem decode_e0e2 (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode_compressed 0xe0e2#16).run m = .ok (spStore 8 24) m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg, sp, zero_extend,
    Sail.BitVec.zeroExtend, Functions.xlen, run_zca_ok m board.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]

theorem decode_e4e6 (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode_compressed 0xe4e6#16).run m = .ok (spStore 9 25) m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg, sp, zero_extend,
    Sail.BitVec.zeroExtend, Functions.xlen, run_zca_ok m board.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]

theorem decode_e8ea (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode_compressed 0xe8ea#16).run m = .ok (spStore 10 26) m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg, sp, zero_extend,
    Sail.BitVec.zeroExtend, Functions.xlen, run_zca_ok m board.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]

theorem decode_6082 (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode_compressed 0x6082#16).run m = .ok (spLoad 0 1) m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg, sp, zero_extend,
    Sail.BitVec.zeroExtend, Functions.xlen, run_zca_ok m board.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]

theorem decode_64a2 (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode_compressed 0x64a2#16).run m = .ok (spLoad 1 9) m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg, sp, zero_extend,
    Sail.BitVec.zeroExtend, Functions.xlen, run_zca_ok m board.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]

theorem decode_6942 (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode_compressed 0x6942#16).run m = .ok (spLoad 2 18) m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg, sp, zero_extend,
    Sail.BitVec.zeroExtend, Functions.xlen, run_zca_ok m board.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]

theorem decode_69e2 (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode_compressed 0x69e2#16).run m = .ok (spLoad 3 19) m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg, sp, zero_extend,
    Sail.BitVec.zeroExtend, Functions.xlen, run_zca_ok m board.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]

theorem decode_7a02 (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode_compressed 0x7a02#16).run m = .ok (spLoad 4 20) m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg, sp, zero_extend,
    Sail.BitVec.zeroExtend, Functions.xlen, run_zca_ok m board.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]

theorem decode_7aa2 (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode_compressed 0x7aa2#16).run m = .ok (spLoad 5 21) m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg, sp, zero_extend,
    Sail.BitVec.zeroExtend, Functions.xlen, run_zca_ok m board.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]

theorem decode_7b42 (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode_compressed 0x7b42#16).run m = .ok (spLoad 6 22) m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg, sp, zero_extend,
    Sail.BitVec.zeroExtend, Functions.xlen, run_zca_ok m board.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]

theorem decode_7be2 (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode_compressed 0x7be2#16).run m = .ok (spLoad 7 23) m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg, sp, zero_extend,
    Sail.BitVec.zeroExtend, Functions.xlen, run_zca_ok m board.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]

theorem decode_6c06 (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode_compressed 0x6c06#16).run m = .ok (spLoad 8 24) m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg, sp, zero_extend,
    Sail.BitVec.zeroExtend, Functions.xlen, run_zca_ok m board.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]

theorem decode_6ca6 (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode_compressed 0x6ca6#16).run m = .ok (spLoad 9 25) m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg, sp, zero_extend,
    Sail.BitVec.zeroExtend, Functions.xlen, run_zca_ok m board.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]

theorem decode_6d46 (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode_compressed 0x6d46#16).run m = .ok (spLoad 10 26) m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg, sp, zero_extend,
    Sail.BitVec.zeroExtend, Functions.xlen, run_zca_ok m board.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]

theorem decode_6125 (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode_compressed 0x6125#16).run m = .ok (release) m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg, sp, zero_extend,
    Sail.BitVec.zeroExtend, Functions.xlen, run_zca_ok m board.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]

theorem decode_8082 (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode_compressed 0x8082#16).run m = .ok (cret) m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg, sp, zero_extend,
    Sail.BitVec.zeroExtend, Functions.xlen, run_zca_ok m board.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]

theorem decode_808b7 (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode 0x808b7#32).run m = .ok (lui 0x80) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m board.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

theorem decode_6885 (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode_compressed 0x6885#16).run m = .ok (clui 1) m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg, sp, zero_extend,
    Sail.BitVec.zeroExtend, Functions.xlen, run_zca_ok m board.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]

theorem decode_12088893 (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode 0x12088893#32).run m = .ok (addi 17 17 0x120) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m board.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

theorem decode_98aa (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode_compressed 0x98aa#16).run m = .ok (cadd) m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg, sp, zero_extend,
    Sail.BitVec.zeroExtend, Functions.xlen, run_zca_ok m board.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]

theorem decode_8b283 (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode 0x8b283#32).run m = .ok (ldu 5 0) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m board.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

theorem decode_4305 (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode_compressed 0x4305#16).run m = .ok (cli 6 1) m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg, sp, zero_extend,
    Sail.BitVec.zeroExtend, Functions.xlen, run_zca_ok m board.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]

theorem decode_29c8b7 (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode 0x29c8b7#32).run m = .ok (lui 0x29c) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m board.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

theorem decode_28888893 (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode 0x28888893#32).run m = .ok (addi 17 17 0x288) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m board.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

theorem decode_688d (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode_compressed 0x688d#16).run m = .ok (clui 3) m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg, sp, zero_extend,
    Sail.BitVec.zeroExtend, Functions.xlen, run_zca_ok m board.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]

theorem decode_88888893 (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode 0x88888893#32).run m = .ok (addi 17 17 0x888) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m board.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

theorem decode_8b383 (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode 0x8b383#32).run m = .ok (ldu 7 0) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m board.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

theorem decode_40728333 (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode 0x40728333#32).run m = .ok (compare) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m board.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

theorem decode_603333 (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode 0x603333#32).run m = .ok (choose) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m board.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

theorem decode_4301 (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode_compressed 0x4301#16).run m = .ok (cli 6 0) m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg, sp, zero_extend,
    Sail.BitVec.zeroExtend, Functions.xlen, run_zca_ok m board.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]

theorem decode_65b023 (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode 0x65b023#32).run m = .ok (st 6 0) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m board.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

theorem decode_55b423 (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode 0x55b423#32).run m = .ok (st 5 8) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m board.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

theorem decode_4501 (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode_compressed 0x4501#16).run m = .ok (cli 10 0) m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg, sp, zero_extend,
    Sail.BitVec.zeroExtend, Functions.xlen, run_zca_ok m board.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]

end Lantern.Proofs.RISCV64.lantern_node_eth1_check

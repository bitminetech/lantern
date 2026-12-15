import LanternProofs.RISCV64.lantern_payload_vote.Execution

namespace Lantern.Proofs.RISCV64.lantern_payload_vote

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Proofs.RISCV64.lantern_node_pending (addi)
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 90000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

private theorem decode_04053e03 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x04053e03#32).run m = .ok (load 28 64) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_02053e83 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x02053e83#32).run m = .ok (load 29 32) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_01de4e33 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x01de4e33#32).run m = .ok (alu 28 28 29 .XOR) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_03853e83 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x03853e83#32).run m = .ok (load 29 56) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_01de7e33 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x01de7e33#32).run m = .ok (alu 28 28 29 .AND) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_000e0e93 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x000e0e93#32).run m = .ok (addi 29 28 0) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_001ede93 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x001ede93#32).run m = .ok (shift 29 29 1 .SRLI) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_00053f83 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00053f83#32).run m = .ok (load 31 0) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_01fefeb3 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x01fefeb3#32).run m = .ok (alu 29 29 31 .AND) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_01fe7e33 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x01fe7e33#32).run m = .ok (alu 28 28 31 .AND) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_01de0e33 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x01de0e33#32).run m = .ok (alu 28 28 29 .ADD) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_002ede93 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x002ede93#32).run m = .ok (shift 29 29 2 .SRLI) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_00853f83 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00853f83#32).run m = .ok (load 31 8) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_004ede93 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x004ede93#32).run m = .ok (shift 29 29 4 .SRLI) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_01053f83 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x01053f83#32).run m = .ok (load 31 16) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_008ede93 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x008ede93#32).run m = .ok (shift 29 29 8 .SRLI) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_01853f83 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x01853f83#32).run m = .ok (load 31 24) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_000e0313 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x000e0313#32).run m = .ok (addi 6 28 0) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_05053e03 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x05053e03#32).run m = .ok (load 28 80) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_04853e83 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x04853e83#32).run m = .ok (load 29 72) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_01c30333 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x01c30333#32).run m = .ok (alu 6 6 28 .ADD) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_06053e03 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x06053e03#32).run m = .ok (load 28 96) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_05853e83 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x05853e83#32).run m = .ok (load 29 88) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_07053e03 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x07053e03#32).run m = .ok (load 28 112) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_06853e83 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x06853e83#32).run m = .ok (load 29 104) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_08053e03 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x08053e03#32).run m = .ok (load 28 128) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_07853e83 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x07853e83#32).run m = .ok (load 29 120) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_09053e03 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x09053e03#32).run m = .ok (load 28 144) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_08853e83 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x08853e83#32).run m = .ok (load 29 136) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_0a053e03 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0a053e03#32).run m = .ok (load 28 160) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_09853e83 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x09853e83#32).run m = .ok (load 29 152) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_0b053e03 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0b053e03#32).run m = .ok (load 28 176) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_0a853e83 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0a853e83#32).run m = .ok (load 29 168) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_00030e13 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00030e13#32).run m = .ok (addi 28 6 0) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_020e5e13 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x020e5e13#32).run m = .ok (shift 28 28 32 .SRLI) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_010e5e13 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x010e5e13#32).run m = .ok (shift 28 28 16 .SRLI) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_03031313 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x03031313#32).run m = .ok (shift 6 6 48 .SLLI) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_03035313 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x03035313#32).run m = .ok (shift 6 6 48 .SRLI) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_03053e03 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x03053e03#32).run m = .ok (load 28 48) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_406e0e33 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x406e0e33#32).run m = .ok (alu 28 28 6 .SUB) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_03fe5e13 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x03fe5e13#32).run m = .ok (shift 28 28 63 .SRLI) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_03fede93 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x03fede93#32).run m = .ok (shift 29 29 63 .SRLI) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_02853f83 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x02853f83#32).run m = .ok (load 31 40) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_0065b023 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0065b023#32).run m = .ok (store 6 0) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_00000513 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00000513#32).run m = .ok (addi 10 0 0) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_00008067 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00008067#32).run m = .ok (returnInst) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decodeAt0 (p : Preset) (m : SailMachine) (b : ScalarBoard m) (i : Fin 261) (lo : 0 ≤ i.val) (hi : i.val < 12) :
    (ext_decode (word p (4 * (i.val : Nat)))).run m = .ok (atIns p i.val) m := by
  rw [wordEncoding]
  have choices : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨ i.val = 6 ∨ i.val = 7 ∨ i.val = 8 ∨ i.val = 9 ∨ i.val = 10 ∨ i.val = 11 := by omega
  rcases choices with h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h]; exact decode_04053e03 m b
  · rw [h]; exact decode_02053e83 m b
  · rw [h]; exact decode_01de4e33 m b
  · rw [h]; exact decode_03853e83 m b
  · rw [h]; exact decode_01de7e33 m b
  · rw [h]; exact decode_000e0e93 m b
  · rw [h]; exact decode_001ede93 m b
  · rw [h]; exact decode_00053f83 m b
  · rw [h]; exact decode_01fefeb3 m b
  · rw [h]; exact decode_01fe7e33 m b
  · rw [h]; exact decode_01de0e33 m b
  · rw [h]; exact decode_000e0e93 m b

private theorem decodeAt12 (p : Preset) (m : SailMachine) (b : ScalarBoard m) (i : Fin 261) (lo : 12 ≤ i.val) (hi : i.val < 24) :
    (ext_decode (word p (4 * (i.val : Nat)))).run m = .ok (atIns p i.val) m := by
  rw [wordEncoding]
  have choices : i.val = 12 ∨ i.val = 13 ∨ i.val = 14 ∨ i.val = 15 ∨ i.val = 16 ∨ i.val = 17 ∨ i.val = 18 ∨ i.val = 19 ∨ i.val = 20 ∨ i.val = 21 ∨ i.val = 22 ∨ i.val = 23 := by omega
  rcases choices with h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h]; exact decode_002ede93 m b
  · rw [h]; exact decode_00853f83 m b
  · rw [h]; exact decode_01fefeb3 m b
  · rw [h]; exact decode_01fe7e33 m b
  · rw [h]; exact decode_01de0e33 m b
  · rw [h]; exact decode_000e0e93 m b
  · rw [h]; exact decode_004ede93 m b
  · rw [h]; exact decode_01053f83 m b
  · rw [h]; exact decode_01fefeb3 m b
  · rw [h]; exact decode_01fe7e33 m b
  · rw [h]; exact decode_01de0e33 m b
  · rw [h]; exact decode_000e0e93 m b

private theorem decodeAt24 (p : Preset) (m : SailMachine) (b : ScalarBoard m) (i : Fin 261) (lo : 24 ≤ i.val) (hi : i.val < 36) :
    (ext_decode (word p (4 * (i.val : Nat)))).run m = .ok (atIns p i.val) m := by
  rw [wordEncoding]
  have choices : i.val = 24 ∨ i.val = 25 ∨ i.val = 26 ∨ i.val = 27 ∨ i.val = 28 ∨ i.val = 29 ∨ i.val = 30 ∨ i.val = 31 ∨ i.val = 32 ∨ i.val = 33 ∨ i.val = 34 ∨ i.val = 35 := by omega
  rcases choices with h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h]; exact decode_008ede93 m b
  · rw [h]; exact decode_01853f83 m b
  · rw [h]; exact decode_01fefeb3 m b
  · rw [h]; exact decode_01fe7e33 m b
  · rw [h]; exact decode_01de0e33 m b
  · rw [h]; exact decode_000e0313 m b
  · rw [h]; exact decode_05053e03 m b
  · rw [h]; exact decode_02053e83 m b
  · rw [h]; exact decode_01de4e33 m b
  · rw [h]; exact decode_04853e83 m b
  · rw [h]; exact decode_01de7e33 m b
  · rw [h]; exact decode_000e0e93 m b

private theorem decodeAt36 (p : Preset) (m : SailMachine) (b : ScalarBoard m) (i : Fin 261) (lo : 36 ≤ i.val) (hi : i.val < 48) :
    (ext_decode (word p (4 * (i.val : Nat)))).run m = .ok (atIns p i.val) m := by
  rw [wordEncoding]
  have choices : i.val = 36 ∨ i.val = 37 ∨ i.val = 38 ∨ i.val = 39 ∨ i.val = 40 ∨ i.val = 41 ∨ i.val = 42 ∨ i.val = 43 ∨ i.val = 44 ∨ i.val = 45 ∨ i.val = 46 ∨ i.val = 47 := by omega
  rcases choices with h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h]; exact decode_001ede93 m b
  · rw [h]; exact decode_00053f83 m b
  · rw [h]; exact decode_01fefeb3 m b
  · rw [h]; exact decode_01fe7e33 m b
  · rw [h]; exact decode_01de0e33 m b
  · rw [h]; exact decode_000e0e93 m b
  · rw [h]; exact decode_002ede93 m b
  · rw [h]; exact decode_00853f83 m b
  · rw [h]; exact decode_01fefeb3 m b
  · rw [h]; exact decode_01fe7e33 m b
  · rw [h]; exact decode_01de0e33 m b
  · rw [h]; exact decode_000e0e93 m b

private theorem decodeAt48 (p : Preset) (m : SailMachine) (b : ScalarBoard m) (i : Fin 261) (lo : 48 ≤ i.val) (hi : i.val < 60) :
    (ext_decode (word p (4 * (i.val : Nat)))).run m = .ok (atIns p i.val) m := by
  rw [wordEncoding]
  have choices : i.val = 48 ∨ i.val = 49 ∨ i.val = 50 ∨ i.val = 51 ∨ i.val = 52 ∨ i.val = 53 ∨ i.val = 54 ∨ i.val = 55 ∨ i.val = 56 ∨ i.val = 57 ∨ i.val = 58 ∨ i.val = 59 := by omega
  rcases choices with h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h]; exact decode_004ede93 m b
  · rw [h]; exact decode_01053f83 m b
  · rw [h]; exact decode_01fefeb3 m b
  · rw [h]; exact decode_01fe7e33 m b
  · rw [h]; exact decode_01de0e33 m b
  · rw [h]; exact decode_000e0e93 m b
  · rw [h]; exact decode_008ede93 m b
  · rw [h]; exact decode_01853f83 m b
  · rw [h]; exact decode_01fefeb3 m b
  · rw [h]; exact decode_01fe7e33 m b
  · rw [h]; exact decode_01de0e33 m b
  · rw [h]; exact decode_01c30333 m b

private theorem decodeAt60 (p : Preset) (m : SailMachine) (b : ScalarBoard m) (i : Fin 261) (lo : 60 ≤ i.val) (hi : i.val < 72) :
    (ext_decode (word p (4 * (i.val : Nat)))).run m = .ok (atIns p i.val) m := by
  rw [wordEncoding]
  have choices : i.val = 60 ∨ i.val = 61 ∨ i.val = 62 ∨ i.val = 63 ∨ i.val = 64 ∨ i.val = 65 ∨ i.val = 66 ∨ i.val = 67 ∨ i.val = 68 ∨ i.val = 69 ∨ i.val = 70 ∨ i.val = 71 := by omega
  rcases choices with h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h]; exact decode_06053e03 m b
  · rw [h]; exact decode_02053e83 m b
  · rw [h]; exact decode_01de4e33 m b
  · rw [h]; exact decode_05853e83 m b
  · rw [h]; exact decode_01de7e33 m b
  · rw [h]; exact decode_000e0e93 m b
  · rw [h]; exact decode_001ede93 m b
  · rw [h]; exact decode_00053f83 m b
  · rw [h]; exact decode_01fefeb3 m b
  · rw [h]; exact decode_01fe7e33 m b
  · rw [h]; exact decode_01de0e33 m b
  · rw [h]; exact decode_000e0e93 m b

private theorem decodeAt72 (p : Preset) (m : SailMachine) (b : ScalarBoard m) (i : Fin 261) (lo : 72 ≤ i.val) (hi : i.val < 84) :
    (ext_decode (word p (4 * (i.val : Nat)))).run m = .ok (atIns p i.val) m := by
  rw [wordEncoding]
  have choices : i.val = 72 ∨ i.val = 73 ∨ i.val = 74 ∨ i.val = 75 ∨ i.val = 76 ∨ i.val = 77 ∨ i.val = 78 ∨ i.val = 79 ∨ i.val = 80 ∨ i.val = 81 ∨ i.val = 82 ∨ i.val = 83 := by omega
  rcases choices with h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h]; exact decode_002ede93 m b
  · rw [h]; exact decode_00853f83 m b
  · rw [h]; exact decode_01fefeb3 m b
  · rw [h]; exact decode_01fe7e33 m b
  · rw [h]; exact decode_01de0e33 m b
  · rw [h]; exact decode_000e0e93 m b
  · rw [h]; exact decode_004ede93 m b
  · rw [h]; exact decode_01053f83 m b
  · rw [h]; exact decode_01fefeb3 m b
  · rw [h]; exact decode_01fe7e33 m b
  · rw [h]; exact decode_01de0e33 m b
  · rw [h]; exact decode_000e0e93 m b

private theorem decodeAt84 (p : Preset) (m : SailMachine) (b : ScalarBoard m) (i : Fin 261) (lo : 84 ≤ i.val) (hi : i.val < 96) :
    (ext_decode (word p (4 * (i.val : Nat)))).run m = .ok (atIns p i.val) m := by
  rw [wordEncoding]
  have choices : i.val = 84 ∨ i.val = 85 ∨ i.val = 86 ∨ i.val = 87 ∨ i.val = 88 ∨ i.val = 89 ∨ i.val = 90 ∨ i.val = 91 ∨ i.val = 92 ∨ i.val = 93 ∨ i.val = 94 ∨ i.val = 95 := by omega
  rcases choices with h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h]; exact decode_008ede93 m b
  · rw [h]; exact decode_01853f83 m b
  · rw [h]; exact decode_01fefeb3 m b
  · rw [h]; exact decode_01fe7e33 m b
  · rw [h]; exact decode_01de0e33 m b
  · rw [h]; exact decode_01c30333 m b
  · rw [h]; exact decode_07053e03 m b
  · rw [h]; exact decode_02053e83 m b
  · rw [h]; exact decode_01de4e33 m b
  · rw [h]; exact decode_06853e83 m b
  · rw [h]; exact decode_01de7e33 m b
  · rw [h]; exact decode_000e0e93 m b

private theorem decodeAt96 (p : Preset) (m : SailMachine) (b : ScalarBoard m) (i : Fin 261) (lo : 96 ≤ i.val) (hi : i.val < 108) :
    (ext_decode (word p (4 * (i.val : Nat)))).run m = .ok (atIns p i.val) m := by
  rw [wordEncoding]
  have choices : i.val = 96 ∨ i.val = 97 ∨ i.val = 98 ∨ i.val = 99 ∨ i.val = 100 ∨ i.val = 101 ∨ i.val = 102 ∨ i.val = 103 ∨ i.val = 104 ∨ i.val = 105 ∨ i.val = 106 ∨ i.val = 107 := by omega
  rcases choices with h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h]; exact decode_001ede93 m b
  · rw [h]; exact decode_00053f83 m b
  · rw [h]; exact decode_01fefeb3 m b
  · rw [h]; exact decode_01fe7e33 m b
  · rw [h]; exact decode_01de0e33 m b
  · rw [h]; exact decode_000e0e93 m b
  · rw [h]; exact decode_002ede93 m b
  · rw [h]; exact decode_00853f83 m b
  · rw [h]; exact decode_01fefeb3 m b
  · rw [h]; exact decode_01fe7e33 m b
  · rw [h]; exact decode_01de0e33 m b
  · rw [h]; exact decode_000e0e93 m b

private theorem decodeAt108 (p : Preset) (m : SailMachine) (b : ScalarBoard m) (i : Fin 261) (lo : 108 ≤ i.val) (hi : i.val < 120) :
    (ext_decode (word p (4 * (i.val : Nat)))).run m = .ok (atIns p i.val) m := by
  rw [wordEncoding]
  have choices : i.val = 108 ∨ i.val = 109 ∨ i.val = 110 ∨ i.val = 111 ∨ i.val = 112 ∨ i.val = 113 ∨ i.val = 114 ∨ i.val = 115 ∨ i.val = 116 ∨ i.val = 117 ∨ i.val = 118 ∨ i.val = 119 := by omega
  rcases choices with h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h]; exact decode_004ede93 m b
  · rw [h]; exact decode_01053f83 m b
  · rw [h]; exact decode_01fefeb3 m b
  · rw [h]; exact decode_01fe7e33 m b
  · rw [h]; exact decode_01de0e33 m b
  · rw [h]; exact decode_000e0e93 m b
  · rw [h]; exact decode_008ede93 m b
  · rw [h]; exact decode_01853f83 m b
  · rw [h]; exact decode_01fefeb3 m b
  · rw [h]; exact decode_01fe7e33 m b
  · rw [h]; exact decode_01de0e33 m b
  · rw [h]; exact decode_01c30333 m b

private theorem decodeAt120 (p : Preset) (m : SailMachine) (b : ScalarBoard m) (i : Fin 261) (lo : 120 ≤ i.val) (hi : i.val < 132) :
    (ext_decode (word p (4 * (i.val : Nat)))).run m = .ok (atIns p i.val) m := by
  rw [wordEncoding]
  have choices : i.val = 120 ∨ i.val = 121 ∨ i.val = 122 ∨ i.val = 123 ∨ i.val = 124 ∨ i.val = 125 ∨ i.val = 126 ∨ i.val = 127 ∨ i.val = 128 ∨ i.val = 129 ∨ i.val = 130 ∨ i.val = 131 := by omega
  rcases choices with h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h]; exact decode_08053e03 m b
  · rw [h]; exact decode_02053e83 m b
  · rw [h]; exact decode_01de4e33 m b
  · rw [h]; exact decode_07853e83 m b
  · rw [h]; exact decode_01de7e33 m b
  · rw [h]; exact decode_000e0e93 m b
  · rw [h]; exact decode_001ede93 m b
  · rw [h]; exact decode_00053f83 m b
  · rw [h]; exact decode_01fefeb3 m b
  · rw [h]; exact decode_01fe7e33 m b
  · rw [h]; exact decode_01de0e33 m b
  · rw [h]; exact decode_000e0e93 m b

private theorem decodeAt132 (p : Preset) (m : SailMachine) (b : ScalarBoard m) (i : Fin 261) (lo : 132 ≤ i.val) (hi : i.val < 144) :
    (ext_decode (word p (4 * (i.val : Nat)))).run m = .ok (atIns p i.val) m := by
  rw [wordEncoding]
  have choices : i.val = 132 ∨ i.val = 133 ∨ i.val = 134 ∨ i.val = 135 ∨ i.val = 136 ∨ i.val = 137 ∨ i.val = 138 ∨ i.val = 139 ∨ i.val = 140 ∨ i.val = 141 ∨ i.val = 142 ∨ i.val = 143 := by omega
  rcases choices with h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h]; exact decode_002ede93 m b
  · rw [h]; exact decode_00853f83 m b
  · rw [h]; exact decode_01fefeb3 m b
  · rw [h]; exact decode_01fe7e33 m b
  · rw [h]; exact decode_01de0e33 m b
  · rw [h]; exact decode_000e0e93 m b
  · rw [h]; exact decode_004ede93 m b
  · rw [h]; exact decode_01053f83 m b
  · rw [h]; exact decode_01fefeb3 m b
  · rw [h]; exact decode_01fe7e33 m b
  · rw [h]; exact decode_01de0e33 m b
  · rw [h]; exact decode_000e0e93 m b

private theorem decodeAt144 (p : Preset) (m : SailMachine) (b : ScalarBoard m) (i : Fin 261) (lo : 144 ≤ i.val) (hi : i.val < 156) :
    (ext_decode (word p (4 * (i.val : Nat)))).run m = .ok (atIns p i.val) m := by
  rw [wordEncoding]
  have choices : i.val = 144 ∨ i.val = 145 ∨ i.val = 146 ∨ i.val = 147 ∨ i.val = 148 ∨ i.val = 149 ∨ i.val = 150 ∨ i.val = 151 ∨ i.val = 152 ∨ i.val = 153 ∨ i.val = 154 ∨ i.val = 155 := by omega
  rcases choices with h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h]; exact decode_008ede93 m b
  · rw [h]; exact decode_01853f83 m b
  · rw [h]; exact decode_01fefeb3 m b
  · rw [h]; exact decode_01fe7e33 m b
  · rw [h]; exact decode_01de0e33 m b
  · rw [h]; exact decode_01c30333 m b
  · rw [h]; exact decode_09053e03 m b
  · rw [h]; exact decode_02053e83 m b
  · rw [h]; exact decode_01de4e33 m b
  · rw [h]; exact decode_08853e83 m b
  · rw [h]; exact decode_01de7e33 m b
  · rw [h]; exact decode_000e0e93 m b

private theorem decodeAt156 (p : Preset) (m : SailMachine) (b : ScalarBoard m) (i : Fin 261) (lo : 156 ≤ i.val) (hi : i.val < 168) :
    (ext_decode (word p (4 * (i.val : Nat)))).run m = .ok (atIns p i.val) m := by
  rw [wordEncoding]
  have choices : i.val = 156 ∨ i.val = 157 ∨ i.val = 158 ∨ i.val = 159 ∨ i.val = 160 ∨ i.val = 161 ∨ i.val = 162 ∨ i.val = 163 ∨ i.val = 164 ∨ i.val = 165 ∨ i.val = 166 ∨ i.val = 167 := by omega
  rcases choices with h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h]; exact decode_001ede93 m b
  · rw [h]; exact decode_00053f83 m b
  · rw [h]; exact decode_01fefeb3 m b
  · rw [h]; exact decode_01fe7e33 m b
  · rw [h]; exact decode_01de0e33 m b
  · rw [h]; exact decode_000e0e93 m b
  · rw [h]; exact decode_002ede93 m b
  · rw [h]; exact decode_00853f83 m b
  · rw [h]; exact decode_01fefeb3 m b
  · rw [h]; exact decode_01fe7e33 m b
  · rw [h]; exact decode_01de0e33 m b
  · rw [h]; exact decode_000e0e93 m b

private theorem decodeAt168 (p : Preset) (m : SailMachine) (b : ScalarBoard m) (i : Fin 261) (lo : 168 ≤ i.val) (hi : i.val < 180) :
    (ext_decode (word p (4 * (i.val : Nat)))).run m = .ok (atIns p i.val) m := by
  rw [wordEncoding]
  have choices : i.val = 168 ∨ i.val = 169 ∨ i.val = 170 ∨ i.val = 171 ∨ i.val = 172 ∨ i.val = 173 ∨ i.val = 174 ∨ i.val = 175 ∨ i.val = 176 ∨ i.val = 177 ∨ i.val = 178 ∨ i.val = 179 := by omega
  rcases choices with h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h]; exact decode_004ede93 m b
  · rw [h]; exact decode_01053f83 m b
  · rw [h]; exact decode_01fefeb3 m b
  · rw [h]; exact decode_01fe7e33 m b
  · rw [h]; exact decode_01de0e33 m b
  · rw [h]; exact decode_000e0e93 m b
  · rw [h]; exact decode_008ede93 m b
  · rw [h]; exact decode_01853f83 m b
  · rw [h]; exact decode_01fefeb3 m b
  · rw [h]; exact decode_01fe7e33 m b
  · rw [h]; exact decode_01de0e33 m b
  · rw [h]; exact decode_01c30333 m b

private theorem decodeAt180 (p : Preset) (m : SailMachine) (b : ScalarBoard m) (i : Fin 261) (lo : 180 ≤ i.val) (hi : i.val < 192) :
    (ext_decode (word p (4 * (i.val : Nat)))).run m = .ok (atIns p i.val) m := by
  rw [wordEncoding]
  have choices : i.val = 180 ∨ i.val = 181 ∨ i.val = 182 ∨ i.val = 183 ∨ i.val = 184 ∨ i.val = 185 ∨ i.val = 186 ∨ i.val = 187 ∨ i.val = 188 ∨ i.val = 189 ∨ i.val = 190 ∨ i.val = 191 := by omega
  rcases choices with h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h]; exact decode_0a053e03 m b
  · rw [h]; exact decode_02053e83 m b
  · rw [h]; exact decode_01de4e33 m b
  · rw [h]; exact decode_09853e83 m b
  · rw [h]; exact decode_01de7e33 m b
  · rw [h]; exact decode_000e0e93 m b
  · rw [h]; exact decode_001ede93 m b
  · rw [h]; exact decode_00053f83 m b
  · rw [h]; exact decode_01fefeb3 m b
  · rw [h]; exact decode_01fe7e33 m b
  · rw [h]; exact decode_01de0e33 m b
  · rw [h]; exact decode_000e0e93 m b

private theorem decodeAt192 (p : Preset) (m : SailMachine) (b : ScalarBoard m) (i : Fin 261) (lo : 192 ≤ i.val) (hi : i.val < 204) :
    (ext_decode (word p (4 * (i.val : Nat)))).run m = .ok (atIns p i.val) m := by
  rw [wordEncoding]
  have choices : i.val = 192 ∨ i.val = 193 ∨ i.val = 194 ∨ i.val = 195 ∨ i.val = 196 ∨ i.val = 197 ∨ i.val = 198 ∨ i.val = 199 ∨ i.val = 200 ∨ i.val = 201 ∨ i.val = 202 ∨ i.val = 203 := by omega
  rcases choices with h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h]; exact decode_002ede93 m b
  · rw [h]; exact decode_00853f83 m b
  · rw [h]; exact decode_01fefeb3 m b
  · rw [h]; exact decode_01fe7e33 m b
  · rw [h]; exact decode_01de0e33 m b
  · rw [h]; exact decode_000e0e93 m b
  · rw [h]; exact decode_004ede93 m b
  · rw [h]; exact decode_01053f83 m b
  · rw [h]; exact decode_01fefeb3 m b
  · rw [h]; exact decode_01fe7e33 m b
  · rw [h]; exact decode_01de0e33 m b
  · rw [h]; exact decode_000e0e93 m b

private theorem decodeAt204 (p : Preset) (m : SailMachine) (b : ScalarBoard m) (i : Fin 261) (lo : 204 ≤ i.val) (hi : i.val < 216) :
    (ext_decode (word p (4 * (i.val : Nat)))).run m = .ok (atIns p i.val) m := by
  rw [wordEncoding]
  have choices : i.val = 204 ∨ i.val = 205 ∨ i.val = 206 ∨ i.val = 207 ∨ i.val = 208 ∨ i.val = 209 ∨ i.val = 210 ∨ i.val = 211 ∨ i.val = 212 ∨ i.val = 213 ∨ i.val = 214 ∨ i.val = 215 := by omega
  rcases choices with h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h]; exact decode_008ede93 m b
  · rw [h]; exact decode_01853f83 m b
  · rw [h]; exact decode_01fefeb3 m b
  · rw [h]; exact decode_01fe7e33 m b
  · rw [h]; exact decode_01de0e33 m b
  · rw [h]; exact decode_01c30333 m b
  · rw [h]; exact decode_0b053e03 m b
  · rw [h]; exact decode_02053e83 m b
  · rw [h]; exact decode_01de4e33 m b
  · rw [h]; exact decode_0a853e83 m b
  · rw [h]; exact decode_01de7e33 m b
  · rw [h]; exact decode_000e0e93 m b

private theorem decodeAt216 (p : Preset) (m : SailMachine) (b : ScalarBoard m) (i : Fin 261) (lo : 216 ≤ i.val) (hi : i.val < 228) :
    (ext_decode (word p (4 * (i.val : Nat)))).run m = .ok (atIns p i.val) m := by
  rw [wordEncoding]
  have choices : i.val = 216 ∨ i.val = 217 ∨ i.val = 218 ∨ i.val = 219 ∨ i.val = 220 ∨ i.val = 221 ∨ i.val = 222 ∨ i.val = 223 ∨ i.val = 224 ∨ i.val = 225 ∨ i.val = 226 ∨ i.val = 227 := by omega
  rcases choices with h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h]; exact decode_001ede93 m b
  · rw [h]; exact decode_00053f83 m b
  · rw [h]; exact decode_01fefeb3 m b
  · rw [h]; exact decode_01fe7e33 m b
  · rw [h]; exact decode_01de0e33 m b
  · rw [h]; exact decode_000e0e93 m b
  · rw [h]; exact decode_002ede93 m b
  · rw [h]; exact decode_00853f83 m b
  · rw [h]; exact decode_01fefeb3 m b
  · rw [h]; exact decode_01fe7e33 m b
  · rw [h]; exact decode_01de0e33 m b
  · rw [h]; exact decode_000e0e93 m b

private theorem decodeAt228 (p : Preset) (m : SailMachine) (b : ScalarBoard m) (i : Fin 261) (lo : 228 ≤ i.val) (hi : i.val < 240) :
    (ext_decode (word p (4 * (i.val : Nat)))).run m = .ok (atIns p i.val) m := by
  rw [wordEncoding]
  have choices : i.val = 228 ∨ i.val = 229 ∨ i.val = 230 ∨ i.val = 231 ∨ i.val = 232 ∨ i.val = 233 ∨ i.val = 234 ∨ i.val = 235 ∨ i.val = 236 ∨ i.val = 237 ∨ i.val = 238 ∨ i.val = 239 := by omega
  rcases choices with h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h]; exact decode_004ede93 m b
  · rw [h]; exact decode_01053f83 m b
  · rw [h]; exact decode_01fefeb3 m b
  · rw [h]; exact decode_01fe7e33 m b
  · rw [h]; exact decode_01de0e33 m b
  · rw [h]; exact decode_000e0e93 m b
  · rw [h]; exact decode_008ede93 m b
  · rw [h]; exact decode_01853f83 m b
  · rw [h]; exact decode_01fefeb3 m b
  · rw [h]; exact decode_01fe7e33 m b
  · rw [h]; exact decode_01de0e33 m b
  · rw [h]; exact decode_01c30333 m b

private theorem decodeAt240 (p : Preset) (m : SailMachine) (b : ScalarBoard m) (i : Fin 261) (lo : 240 ≤ i.val) (hi : i.val < 252) :
    (ext_decode (word p (4 * (i.val : Nat)))).run m = .ok (atIns p i.val) m := by
  rw [wordEncoding]
  have choices : i.val = 240 ∨ i.val = 241 ∨ i.val = 242 ∨ i.val = 243 ∨ i.val = 244 ∨ i.val = 245 ∨ i.val = 246 ∨ i.val = 247 ∨ i.val = 248 ∨ i.val = 249 ∨ i.val = 250 ∨ i.val = 251 := by omega
  rcases choices with h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h]; exact decode_00030e13 m b
  · rw [h]; exact decode_020e5e13 m b
  · rw [h]; exact decode_01c30333 m b
  · rw [h]; exact decode_00030e13 m b
  · rw [h]; exact decode_010e5e13 m b
  · rw [h]; exact decode_01c30333 m b
  · rw [h]; exact decode_03031313 m b
  · rw [h]; exact decode_03035313 m b
  · rw [h]; exact decode_03053e03 m b
  · rw [h]; exact decode_406e0e33 m b
  · rw [h]; exact decode_03fe5e13 m b
  · rw [h]; exact decode_02053e83 m b

private theorem decodeAt252 (p : Preset) (m : SailMachine) (b : ScalarBoard m) (i : Fin 261) (lo : 252 ≤ i.val) (_hi : i.val < 261) :
    (ext_decode (word p (4 * (i.val : Nat)))).run m = .ok (atIns p i.val) m := by
  rw [wordEncoding]
  have choices : i.val = 252 ∨ i.val = 253 ∨ i.val = 254 ∨ i.val = 255 ∨ i.val = 256 ∨ i.val = 257 ∨ i.val = 258 ∨ i.val = 259 ∨ i.val = 260 := by omega
  rcases choices with h | h | h | h | h | h | h | h | h
  · rw [h]; exact decode_03fede93 m b
  · rw [h]; exact decode_01de4e33 m b
  · rw [h]; exact decode_02853f83 m b
  · rw [h]; exact decode_01fe7e33 m b
  · rw [h]; exact decode_01de4e33 m b
  · rw [h]; exact decode_000e0313 m b
  · rw [h]; exact decode_0065b023 m b
  · rw [h]; exact decode_00000513 m b
  · rw [h]; exact decode_00008067 m b

theorem decodeAt (p : Preset) (m : SailMachine) (b : ScalarBoard m) (i : Fin 261) :
    (ext_decode (word p (4 * (i.val : Nat)))).run m = .ok (atIns p i.val) m := by
  by_cases h12 : i.val < 12
  · exact decodeAt0 p m b i (by omega) h12
  by_cases h24 : i.val < 24
  · exact decodeAt12 p m b i (by omega) h24
  by_cases h36 : i.val < 36
  · exact decodeAt24 p m b i (by omega) h36
  by_cases h48 : i.val < 48
  · exact decodeAt36 p m b i (by omega) h48
  by_cases h60 : i.val < 60
  · exact decodeAt48 p m b i (by omega) h60
  by_cases h72 : i.val < 72
  · exact decodeAt60 p m b i (by omega) h72
  by_cases h84 : i.val < 84
  · exact decodeAt72 p m b i (by omega) h84
  by_cases h96 : i.val < 96
  · exact decodeAt84 p m b i (by omega) h96
  by_cases h108 : i.val < 108
  · exact decodeAt96 p m b i (by omega) h108
  by_cases h120 : i.val < 120
  · exact decodeAt108 p m b i (by omega) h120
  by_cases h132 : i.val < 132
  · exact decodeAt120 p m b i (by omega) h132
  by_cases h144 : i.val < 144
  · exact decodeAt132 p m b i (by omega) h144
  by_cases h156 : i.val < 156
  · exact decodeAt144 p m b i (by omega) h156
  by_cases h168 : i.val < 168
  · exact decodeAt156 p m b i (by omega) h168
  by_cases h180 : i.val < 180
  · exact decodeAt168 p m b i (by omega) h180
  by_cases h192 : i.val < 192
  · exact decodeAt180 p m b i (by omega) h192
  by_cases h204 : i.val < 204
  · exact decodeAt192 p m b i (by omega) h204
  by_cases h216 : i.val < 216
  · exact decodeAt204 p m b i (by omega) h216
  by_cases h228 : i.val < 228
  · exact decodeAt216 p m b i (by omega) h228
  by_cases h240 : i.val < 240
  · exact decodeAt228 p m b i (by omega) h240
  by_cases h252 : i.val < 252
  · exact decodeAt240 p m b i (by omega) h252
  by_cases h261 : i.val < 261
  · exact decodeAt252 p m b i (by omega) h261
  omega

theorem loaded_read2 {m : Lantern.Reference.Memory} {base : Addr}
    (h : (∀ i < 1044, m (base + addr i) = linkedByte preset i)) {off : Nat} (ho : off + 2 ≤ 1044) :
    readValue m (base + addr off) 2 = half preset off := by
  simp only [readValue, halfAt]
  rw [BitVec.add_assoc, ← show addr 1 = 1#64 by rfl, ← BitVec.ofNat_add, h _ (by omega), h _ (by omega)]

theorem loaded_read4 {m : Lantern.Reference.Memory} {base : Addr}
    (h : (∀ i < 1044, m (base + addr i) = linkedByte preset i)) {off : Nat} (ho : off + 4 ≤ 1044) :
    readValue m (base + addr off) 4 = word preset off := by
  simp only [readValue_four, read32Mem, wordAt]
  have eq (j : Nat) : base + addr off + addr j = base + addr (off + j) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [eq 1, eq 2, eq 3, h _ (by omega), h _ (by omega), h _ (by omega), h _ (by omega)]

variable {canRead : Addr → Nat → Bool}

theorem pcNat {base : Addr} {m : Lantern.Reference.Memory}
    (h : Placed preset canRead base m) {off : Nat} (ho : off < 1044) :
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
    (h : Placed preset canRead base m) {off n : Nat} (hn : off + n ≤ 1044) :
    canReadSpan canRead (base + addr off) n = true := by
  apply bytePermissions
  intro j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h.mapped _ (by unfold Within; rw [pcNat h (by omega)]; omega)

theorem step32 {base : Addr} {s : CPU} {m m' : SailMachine}
    (agree : StateAgrees canRead m s) (b : ScalarBoard m)
    (hpl : Placed preset canRead base s.mem) (off : Nat) (he : off % 2 = 0) (hr : off + 4 ≤ 1044)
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

end Lantern.Proofs.RISCV64.lantern_payload_vote

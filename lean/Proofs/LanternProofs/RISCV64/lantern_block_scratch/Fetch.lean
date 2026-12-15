import LanternProofs.RISCV64.lantern_block_scratch.Execution

namespace Lantern.Proofs.RISCV64.lantern_block_scratch

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Proofs.RISCV64.lantern_node_pending (addi)
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 15000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

private theorem decode_00053e03 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00053e03#32).run m = .ok (load 28 0) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_003e1e13 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x003e1e13#32).run m = .ok (shift 28 28 3 .SLLI) m := by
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

private theorem decode_00231313 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00231313#32).run m = .ok (shift 6 6 2 .SLLI) m := by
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

private theorem decode_00131313 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00131313#32).run m = .ok (shift 6 6 1 .SLLI) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_00853e83 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00853e83#32).run m = .ok (load 29 8) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_01d30333 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x01d30333#32).run m = .ok (alu 6 6 29 .ADD) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_01053e83 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x01053e83#32).run m = .ok (load 29 16) m := by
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

private theorem decode_000e0e93 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x000e0e93#32).run m = .ok (addi 29 28 0) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_406e8eb3 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x406e8eb3#32).run m = .ok (alu 29 29 6 .SUB) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_00000f93 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00000f93#32).run m = .ok (addi 31 0 0) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_ffff8f93 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0xffff8f93#32).run m = .ok (addi 31 31 (-1)) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_41cf8fb3 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x41cf8fb3#32).run m = .ok (alu 31 31 28 .SUB) m := by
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

private theorem decode_01fe6e33 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x01fe6e33#32).run m = .ok (alu 28 28 31 .OR) m := by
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

private theorem decode_006fffb3 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x006fffb3#32).run m = .ok (alu 31 31 6 .AND) m := by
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

private theorem decode_fffe0e13 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0xfffe0e13#32).run m = .ok (addi 28 28 (-1)) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_01cefeb3 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x01cefeb3#32).run m = .ok (alu 29 29 28 .AND) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_01853e03 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x01853e03#32).run m = .ok (load 28 24) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_02053e03 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x02053e03#32).run m = .ok (load 28 32) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_02853e03 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x02853e03#32).run m = .ok (load 28 40) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_03053e83 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x03053e83#32).run m = .ok (load 29 48) m := by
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

set_option maxHeartbeats 12000000 in
theorem decodeAt (p : Preset) (m : SailMachine) (b : ScalarBoard m) (i : Fin 74) :
    (ext_decode (word p (4 * (i.val : Nat)))).run m = .ok (atIns p i.val) m := by
  rw [wordEncoding]
  have hi := i.isLt
  have choices : i.val = 0 ∨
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
      i.val = 15 ∨
      i.val = 16 ∨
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
      i.val = 31 ∨
      i.val = 32 ∨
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
      i.val = 47 ∨
      i.val = 48 ∨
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
      i.val = 63 ∨
      i.val = 64 ∨
      i.val = 65 ∨
      i.val = 66 ∨
      i.val = 67 ∨
      i.val = 68 ∨
      i.val = 69 ∨
      i.val = 70 ∨
      i.val = 71 ∨
      i.val = 72 ∨
      i.val = 73 := by omega
  rcases choices with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h]; exact decode_00053e03 m b
  · rw [h]; exact decode_003e1e13 m b
  · rw [h]; exact decode_000e0313 m b
  · rw [h]; exact decode_00231313 m b
  · rw [h]; exact decode_01c30333 m b
  · rw [h]; exact decode_00131313 m b
  · rw [h]; exact decode_00853e83 m b
  · rw [h]; exact decode_01d30333 m b
  · rw [h]; exact decode_01053e83 m b
  · rw [h]; exact decode_01de0e33 m b
  · rw [h]; exact decode_000e0e93 m b
  · rw [h]; exact decode_406e8eb3 m b
  · rw [h]; exact decode_00000f93 m b
  · rw [h]; exact decode_ffff8f93 m b
  · rw [h]; exact decode_41cf8fb3 m b
  · rw [h]; exact decode_00030e13 m b
  · rw [h]; exact decode_01fe6e33 m b
  · rw [h]; exact decode_01de7e33 m b
  · rw [h]; exact decode_006fffb3 m b
  · rw [h]; exact decode_01fe6e33 m b
  · rw [h]; exact decode_03fe5e13 m b
  · rw [h]; exact decode_fffe0e13 m b
  · rw [h]; exact decode_01cefeb3 m b
  · rw [h]; exact decode_01d30333 m b
  · rw [h]; exact decode_01853e03 m b
  · rw [h]; exact decode_000e0e93 m b
  · rw [h]; exact decode_406e8eb3 m b
  · rw [h]; exact decode_00000f93 m b
  · rw [h]; exact decode_ffff8f93 m b
  · rw [h]; exact decode_41cf8fb3 m b
  · rw [h]; exact decode_00030e13 m b
  · rw [h]; exact decode_01fe6e33 m b
  · rw [h]; exact decode_01de7e33 m b
  · rw [h]; exact decode_006fffb3 m b
  · rw [h]; exact decode_01fe6e33 m b
  · rw [h]; exact decode_03fe5e13 m b
  · rw [h]; exact decode_fffe0e13 m b
  · rw [h]; exact decode_01cefeb3 m b
  · rw [h]; exact decode_01d30333 m b
  · rw [h]; exact decode_02053e03 m b
  · rw [h]; exact decode_000e0e93 m b
  · rw [h]; exact decode_406e8eb3 m b
  · rw [h]; exact decode_00000f93 m b
  · rw [h]; exact decode_ffff8f93 m b
  · rw [h]; exact decode_41cf8fb3 m b
  · rw [h]; exact decode_00030e13 m b
  · rw [h]; exact decode_01fe6e33 m b
  · rw [h]; exact decode_01de7e33 m b
  · rw [h]; exact decode_006fffb3 m b
  · rw [h]; exact decode_01fe6e33 m b
  · rw [h]; exact decode_03fe5e13 m b
  · rw [h]; exact decode_fffe0e13 m b
  · rw [h]; exact decode_01cefeb3 m b
  · rw [h]; exact decode_01d30333 m b
  · rw [h]; exact decode_02853e03 m b
  · rw [h]; exact decode_03053e83 m b
  · rw [h]; exact decode_01de0e33 m b
  · rw [h]; exact decode_000e0e93 m b
  · rw [h]; exact decode_406e8eb3 m b
  · rw [h]; exact decode_00000f93 m b
  · rw [h]; exact decode_ffff8f93 m b
  · rw [h]; exact decode_41cf8fb3 m b
  · rw [h]; exact decode_00030e13 m b
  · rw [h]; exact decode_01fe6e33 m b
  · rw [h]; exact decode_01de7e33 m b
  · rw [h]; exact decode_006fffb3 m b
  · rw [h]; exact decode_01fe6e33 m b
  · rw [h]; exact decode_03fe5e13 m b
  · rw [h]; exact decode_fffe0e13 m b
  · rw [h]; exact decode_01cefeb3 m b
  · rw [h]; exact decode_01d30333 m b
  · rw [h]; exact decode_0065b023 m b
  · rw [h]; exact decode_00000513 m b
  · rw [h]; exact decode_00008067 m b

theorem loaded_read2 {m : Lantern.Reference.Memory} {base : Addr}
    (h : (∀ i < 296, m (base + addr i) = linkedByte preset i)) {off : Nat} (ho : off + 2 ≤ 296) :
    readValue m (base + addr off) 2 = half preset off := by
  simp only [readValue, halfAt]
  rw [BitVec.add_assoc, ← show addr 1 = 1#64 by rfl, ← BitVec.ofNat_add, h _ (by omega), h _ (by omega)]

theorem loaded_read4 {m : Lantern.Reference.Memory} {base : Addr}
    (h : (∀ i < 296, m (base + addr i) = linkedByte preset i)) {off : Nat} (ho : off + 4 ≤ 296) :
    readValue m (base + addr off) 4 = word preset off := by
  simp only [readValue_four, read32Mem, wordAt]
  have eq (j : Nat) : base + addr off + addr j = base + addr (off + j) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [eq 1, eq 2, eq 3, h _ (by omega), h _ (by omega), h _ (by omega), h _ (by omega)]

variable {canRead : Addr → Nat → Bool}

theorem pcNat {base : Addr} {m : Lantern.Reference.Memory}
    (h : Placed preset canRead base m) {off : Nat} (ho : off < 296) :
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
    (h : Placed preset canRead base m) {off n : Nat} (hn : off + n ≤ 296) :
    canReadSpan canRead (base + addr off) n = true := by
  apply bytePermissions
  intro j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h.mapped _ (by unfold Within; rw [pcNat h (by omega)]; omega)

theorem step32 {base : Addr} {s : CPU} {m m' : SailMachine}
    (agree : StateAgrees canRead m s) (b : ScalarBoard m)
    (hpl : Placed preset canRead base s.mem) (off : Nat) (he : off % 2 = 0) (hr : off + 4 ≤ 296)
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

end Lantern.Proofs.RISCV64.lantern_block_scratch

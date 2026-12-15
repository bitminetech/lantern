import LanternProofs.RISCV64.lantern_node_eth1_snapshot_size.Execution

namespace Lantern.Proofs.RISCV64.lantern_node_eth1_snapshot_size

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

private theorem decode_00000793 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00000793#32).run m = .ok (addi 15 0 0) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_00000613 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00000613#32).run m = .ok (addi 12 0 0) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_00000693 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00000693#32).run m = .ok (addi 13 0 0) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_00000713 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00000713#32).run m = .ok (addi 14 0 0) m := by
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

private theorem decode_00100313 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00100313#32).run m = .ok (addi 6 0 1) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_02629463 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x02629463#32).run m = .ok (branch 5 6 40 .BNE) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_44053783 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x44053783#32).run m = .ok (load 15 1088) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_02853703 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x02853703#32).run m = .ok (load 14 40) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_45053283 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x45053283#32).run m = .ok (load 5 1104) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_00e2e463 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00e2e463#32).run m = .ok (branch 5 14 8 .BLTU) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_40e28633 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x40e28633#32).run m = .ok (alu 12 5 14 .SUB) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_01000293 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x01000293#32).run m = .ok (addi 5 0 16) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_00c2f463 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00c2f463#32).run m = .ok (branch 5 12 8 .BGEU) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_00028613 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00028613#32).run m = .ok (addi 12 5 0) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_46053683 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x46053683#32).run m = .ok (load 13 1120) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_05800293 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x05800293#32).run m = .ok (addi 5 0 88) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_02578533 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x02578533#32).run m = .ok (mul 10 15 5) m := by
  have slice : BitVec.extractLsb' 12 (14 - 12 + 1) 0x02578533#32 = 0#3 := by decide
  have dec : (encdec_backwards 0x02578533#32).run m = .ok (mul 10 15 5) m := by
    unfold encdec_backwards
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
      run_zicfilp_off m b.bare, run_orM, run_extM_ok m b, encdec_mul_op_backwards,
      Sail.BitVec.extractLsb, BitVec.extractLsb, slice, ite_false, ite_true]
    rfl
  unfold ext_decode
  simp only [↓run_bind,dec,↓run_pure,run_map]
  <;> rfl

private theorem decode_01850513 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x01850513#32).run m = .ok (addi 10 10 24) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_0c800293 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0c800293#32).run m = .ok (addi 5 0 200) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_02560333 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x02560333#32).run m = .ok (mul 6 12 5) m := by
  have slice : BitVec.extractLsb' 12 (14 - 12 + 1) 0x02560333#32 = 0#3 := by decide
  have dec : (encdec_backwards 0x02560333#32).run m = .ok (mul 6 12 5) m := by
    unfold encdec_backwards
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
      run_zicfilp_off m b.bare, run_orM, run_extM_ok m b, encdec_mul_op_backwards,
      Sail.BitVec.extractLsb, BitVec.extractLsb, slice, ite_false, ite_true]
    rfl
  unfold ext_decode
  simp only [↓run_bind,dec,↓run_pure,run_map]
  <;> rfl

private theorem decode_00650533 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00650533#32).run m = .ok (alu 10 10 6 .ADD) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_00569313 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00569313#32).run m = .ok (shift 6 13 5 .SLLI) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_00a5b023 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00a5b023#32).run m = .ok (store 10 0) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_00f5b423 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00f5b423#32).run m = .ok (store 15 8) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_00c5b823 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00c5b823#32).run m = .ok (store 12 16) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_00d5bc23 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00d5bc23#32).run m = .ok (store 13 24) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_02e5b023 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x02e5b023#32).run m = .ok (store 14 32) m := by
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
theorem decodeAt (p : Preset) (m : SailMachine) (b : ScalarBoard m) (i : Fin 31) :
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
      i.val = 30 := by omega
  rcases choices with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h]; exact decode_00000793 m b
  · rw [h]; exact decode_00000613 m b
  · rw [h]; exact decode_00000693 m b
  · rw [h]; exact decode_00000713 m b
  · rw [h]; exact decode_00053283 m b
  · rw [h]; exact decode_00100313 m b
  · rw [h]; exact decode_02629463 m b
  · rw [h]; exact decode_44053783 m b
  · rw [h]; exact decode_02853703 m b
  · rw [h]; exact decode_45053283 m b
  · rw [h]; exact decode_00e2e463 m b
  · rw [h]; exact decode_40e28633 m b
  · rw [h]; exact decode_01000293 m b
  · rw [h]; exact decode_00c2f463 m b
  · rw [h]; exact decode_00028613 m b
  · rw [h]; exact decode_46053683 m b
  · rw [h]; exact decode_05800293 m b
  · rw [h]; exact decode_02578533 m b
  · rw [h]; exact decode_01850513 m b
  · rw [h]; exact decode_0c800293 m b
  · rw [h]; exact decode_02560333 m b
  · rw [h]; exact decode_00650533 m b
  · rw [h]; exact decode_00569313 m b
  · rw [h]; exact decode_00650533 m b
  · rw [h]; exact decode_00a5b023 m b
  · rw [h]; exact decode_00f5b423 m b
  · rw [h]; exact decode_00c5b823 m b
  · rw [h]; exact decode_00d5bc23 m b
  · rw [h]; exact decode_02e5b023 m b
  · rw [h]; exact decode_00000513 m b
  · rw [h]; exact decode_00008067 m b

variable {preset : Preset}

theorem loaded_read2 {m : Lantern.Reference.Memory} {base : Addr}
    (h : (∀ i < 124, m (base + addr i) = linkedByte preset i)) {off : Nat} (ho : off + 2 ≤ 124) :
    readValue m (base + addr off) 2 = half preset off := by
  simp only [readValue, halfAt]
  rw [BitVec.add_assoc, ← show addr 1 = 1#64 by rfl, ← BitVec.ofNat_add, h _ (by omega), h _ (by omega)]

theorem loaded_read4 {m : Lantern.Reference.Memory} {base : Addr}
    (h : (∀ i < 124, m (base + addr i) = linkedByte preset i)) {off : Nat} (ho : off + 4 ≤ 124) :
    readValue m (base + addr off) 4 = word preset off := by
  simp only [readValue_four, read32Mem, wordAt]
  have eq (j : Nat) : base + addr off + addr j = base + addr (off + j) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [eq 1, eq 2, eq 3, h _ (by omega), h _ (by omega), h _ (by omega), h _ (by omega)]

variable {canRead : Addr → Nat → Bool}

theorem pcNat {base : Addr} {m : Lantern.Reference.Memory}
    (h : Placed preset canRead base m) {off : Nat} (ho : off < 124) :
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
    (h : Placed preset canRead base m) {off n : Nat} (hn : off + n ≤ 124) :
    canReadSpan canRead (base + addr off) n = true := by
  apply bytePermissions
  intro j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h.mapped _ (by unfold Within; rw [pcNat h (by omega)]; omega)

theorem step32 {base : Addr} {s : CPU} {m m' : SailMachine}
    (agree : StateAgrees canRead m s) (b : ScalarBoard m)
    (hpl : Placed preset canRead base s.mem) (off : Nat) (he : off % 2 = 0) (hr : off + 4 ≤ 124)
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

end Lantern.Proofs.RISCV64.lantern_node_eth1_snapshot_size

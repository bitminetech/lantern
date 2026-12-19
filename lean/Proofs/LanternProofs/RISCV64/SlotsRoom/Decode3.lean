import LanternProofs.RISCV64.SlotsRoom.Program

noncomputable section
namespace Lantern.Proofs.RISCV64.SlotsRoom

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.SlotsRoom
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)



private theorem runM (m : SailMachine) (b : ScalarBoard m) :
    (currentlyEnabled .Ext_M).run m = .ok true m := by
  rw [currentlyEnabled.eq_def]
  have hm : _get_Misa_M 0x800000000014112d#64 = 1#1 := by decide
  simp [hartSupports, run_andM, run_map, run_readRegister m b.misa, hm] <;> rfl

theorem decode128 (δ : Reloc) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 128 (.Make_instruction_M (.MUL (.Regidx 31,.Regidx 30,.Regidx 30,lantern_store_size.mulOp))) := by
  have h : word δ 128 = 0x3ff0f33#32 := by
    rw [tailWord _ _ (by decide)];decide
  rw [Dec32, h]
  have hb : BitVec.extractLsb' 12 (14 - 12 + 1) 0x3ff0f33#32 = 0#3 := by decide
  have hop : (encdec_mul_op_backwards 0#3).run m = .ok lantern_store_size.mulOp m := rfl
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_orM, hb, hop,
    run_encdec_reg_ok, run_pause_ok, run_zicfilp_off m b.bare, runM m b,
    Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

theorem decode132 (δ : Reloc) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 132 (alu 28 28 30 .SUB) := by
  have h : word δ 132 = 0x41ee0e33#32 := by
    rw [tailWord _ _ (by decide)];decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode136 (δ : Reloc) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 136 (readAt 31 15 24) := by
  have h : word δ 136 = 0x187bf83#32 := by
    rw [tailWord _ _ (by decide)];decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode140 (δ : Reloc) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 140 (.Make_instruction_M (.MUL (.Regidx 11,.Regidx 31,.Regidx 31,lantern_store_size.mulOp))) := by
  have h : word δ 140 = 0x2bf8fb3#32 := by
    rw [tailWord _ _ (by decide)];decide
  rw [Dec32, h]
  have hb : BitVec.extractLsb' 12 (14 - 12 + 1) 0x2bf8fb3#32 = 0#3 := by decide
  have hop : (encdec_mul_op_backwards 0#3).run m = .ok lantern_store_size.mulOp m := rfl
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_orM, hb, hop,
    run_encdec_reg_ok, run_pause_ok, run_zicfilp_off m b.bare, runM m b,
    Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

theorem decode144 (δ : Reloc) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 144 (br 28 31 136 .BLTU) := by
  have h : word δ 144 = 0x9fe6463#32 := by
    rw [tailWord _ _ (by decide)];decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode148 (δ : Reloc) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 148 (addi 11 5 0) := by
  have h : word δ 148 = 0x28593#32 := by
    rw [tailWord _ _ (by decide)];decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode152 (δ : Reloc) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 152 (addi 15 15 40) := by
  have h : word δ 152 = 0x2878793#32 := by
    rw [tailWord _ _ (by decide)];decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode156 (δ : Reloc) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 156 (jump (-76)) := by
  have h : word δ 156 = 0xfb5ff06f#32 := by
    rw [tailWord _ _ (by decide)];decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode160 (δ : Reloc) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 160 (readAt 7 15 8) := by
  have h : word δ 160 = 0x87b383#32 := by
    rw [tailWord _ _ (by decide)];decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode164 (δ : Reloc) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 164 (alu 7 10 7 .ADD) := by
  have h : word δ 164 = 0x7503b3#32 := by
    rw [tailWord _ _ (by decide)];decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

end Lantern.Proofs.RISCV64.SlotsRoom

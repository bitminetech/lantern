import LanternProofs.RISCV64.UpgradeSize.Program

noncomputable section
namespace Lantern.Proofs.RISCV64.UpgradeSize

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.UpgradeSize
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

theorem decode248 (δ : Reloc) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 248 (br 7 0 (16) .BNE) := by
  have h : word δ 248 = 0x39863#32 := by
    rw [tailWord _ _ (by decide)];decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode252 (δ : Reloc) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 252 (addi 5 5 96) := by
  have h : word δ 252 = 0x6028293#32 := by
    rw [tailWord _ _ (by decide)];decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode256 (δ : Reloc) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 256 (.Make_instruction_I (.ITYPE (0x60, .Regidx 5, .Regidx 7, .SLTIU))) := by
  have h : word δ 256 = 0x602b393#32 := by
    rw [tailWord _ _ (by decide)];decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode260 (δ : Reloc) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 260 (br 7 0 (28) .BNE) := by
  have h : word δ 260 = 0x39e63#32 := by
    rw [tailWord _ _ (by decide)];decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode264 (δ : Reloc) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 264 (addi 29 29 192) := by
  have h : word δ 264 = 0xc0e8e93#32 := by
    rw [tailWord _ _ (by decide)];decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode268 (δ : Reloc) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 268 (addi 28 28 4095) := by
  have h : word δ 268 = 0xfffe0e13#32 := by
    rw [tailWord _ _ (by decide)];decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode272 (δ : Reloc) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 272 (jump (-36)) := by
  have h : word δ 272 = 0xfddff06f#32 := by
    rw [tailWord _ _ (by decide)];decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode276 (δ : Reloc) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 276 (publish 5 12 0) := by
  have h : word δ 276 = 0x563023#32 := by
    rw [tailWord _ _ (by decide)];decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode280 (δ : Reloc) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 280 (addi 10 0 0) := by
  have h : word δ 280 = 0x513#32 := by
    rw [tailWord _ _ (by decide)];decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode284 (δ : Reloc) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 284 (return32) := by
  have h : word δ 284 = 0x8067#32 := by
    rw [tailWord _ _ (by decide)];decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

end Lantern.Proofs.RISCV64.UpgradeSize

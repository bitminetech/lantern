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

theorem decode88 (δ : Reloc) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 88 (addi 7 6 0) := by
  have h : word δ 88 = 0x30393#32 := by
    rw [tailWord _ _ (by decide)];decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode92 (δ : Reloc) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 92 (addi 6 7 7) := by
  have h : word δ 92 = 0x738313#32 := by
    rw [tailWord _ _ (by decide)];decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode96 (δ : Reloc) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 96 (br 6 7 192 .BLTU) := by
  have h : word δ 96 = 0xc736063#32 := by
    rw [tailWord _ _ (by decide)];decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode100 (δ : Reloc) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 100 (shift 6 6 3 .SRLI) := by
  have h : word δ 100 = 0x335313#32 := by
    rw [tailWord _ _ (by decide)];decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode104 (δ : Reloc) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 104 (shift 6 6 3 .SLLI) := by
  have h : word δ 104 = 0x331313#32 := by
    rw [tailWord _ _ (by decide)];decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode108 (δ : Reloc) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 108 (alu 5 5 6 .ADD) := by
  have h : word δ 108 = 0x6282b3#32 := by
    rw [tailWord _ _ (by decide)];decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode112 (δ : Reloc) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 112 (br 5 6 176 .BLTU) := by
  have h : word δ 112 = 0xa62e863#32 := by
    rw [tailWord _ _ (by decide)];decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode116 (δ : Reloc) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 116 (addi 13 13 48) := by
  have h : word δ 116 = 0x3068693#32 := by
    rw [tailWord _ _ (by decide)];decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode120 (δ : Reloc) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 120 (jump (-104)) := by
  have h : word δ 120 = 0xf99ff06f#32 := by
    rw [tailWord _ _ (by decide)];decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode124 (δ : Reloc) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 124 (readAt 6 13 8) := by
  have h : word δ 124 = 0x86b303#32 := by
    rw [tailWord _ _ (by decide)];decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

end Lantern.Proofs.RISCV64.UpgradeSize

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

theorem decode48 (δ : Reloc) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 48 (alu 5 6 7 .SUB) := by
  have h : word δ 48 = 0x407302b3#32 := by
    rw [tailWord _ _ (by decide)];decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode52 (δ : Reloc) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 52 (readAt 13 15 8) := by
  have h : word δ 52 = 0x87b683#32 := by
    rw [tailWord _ _ (by decide)];decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode56 (δ : Reloc) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 56 (alu 6 11 13 .SRL) := by
  have h : word δ 56 = 0xd5d333#32 := by
    rw [tailWord _ _ (by decide)];decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode60 (δ : Reloc) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 60 (alu 7 12 13 .SRL) := by
  have h : word δ 60 = 0xd653b3#32 := by
    rw [tailWord _ _ (by decide)];decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode64 (δ : Reloc) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 64 (addi 11 0 0) := by
  have h : word δ 64 = 0x593#32 := by
    rw [tailWord _ _ (by decide)];decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode68 (δ : Reloc) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 68 (br 6 7 8 .BLTU) := by
  have h : word δ 68 = 0x736463#32 := by
    rw [tailWord _ _ (by decide)];decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode72 (δ : Reloc) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 72 (alu 11 6 7 .SUB) := by
  have h : word δ 72 = 0x407305b3#32 := by
    rw [tailWord _ _ (by decide)];decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode76 (δ : Reloc) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 76 (addi 15 15 16) := by
  have h : word δ 76 = 0x1078793#32 := by
    rw [tailWord _ _ (by decide)];decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode80 (δ : Reloc) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 80 (readAt 7 15 0) := by
  have h : word δ 80 = 0x7b383#32 := by
    rw [tailWord _ _ (by decide)];decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode84 (δ : Reloc) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 84 (br 7 0 76 .BEQ) := by
  have h : word δ 84 = 0x4038663#32 := by
    rw [tailWord _ _ (by decide)];decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

end Lantern.Proofs.RISCV64.SlotsRoom

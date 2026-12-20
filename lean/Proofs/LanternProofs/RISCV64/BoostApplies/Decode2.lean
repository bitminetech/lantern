import LanternProofs.RISCV64.BoostApplies.Program

noncomputable section
namespace Lantern.Proofs.RISCV64.BoostApplies

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.BoostApplies
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)

open lantern_store_size (accesses)

theorem wide80 (δ : Preset) : isRVC (half δ 80) = false := by cases δ <;> decide

theorem decode80 (δ : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 80 (readAt 14 11 72) := by
  have h : word δ 80 = 0x485b703 := by cases δ <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem wide84 (δ : Preset) : isRVC (half δ 84) = false := by cases δ <;> decide

theorem decode84 (δ : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 84 (readAt 15 10 264) := by
  have h : word δ 84 = 0x10853783 := by cases δ <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem wide88 (δ : Preset) : isRVC (half δ 88) = false := by cases δ <;> decide

theorem decode88 (δ : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 88 (alu 15 15 10 .ADD) := by
  have h : word δ 88 = 0xa787b3 := by cases δ <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem wide92 (δ : Preset) : isRVC (half δ 92) = false := by cases δ <;> decide

theorem decode92 (δ : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 92 (readAt 16 10 272) := by
  have h : word δ 92 = 0x11053803 := by cases δ <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem wide96 (δ : Preset) : isRVC (half δ 96) = false := by cases δ <;> decide

theorem decode96 (δ : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 96 (br 16 0 48 .BEQ) := by
  have h : word δ 96 = 0x2080863 := by cases δ <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem wide100 (δ : Preset) : isRVC (half δ 100) = false := by cases δ <;> decide

theorem decode100 (δ : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 100 (br 15 11 32 .BEQ) := by
  have h : word δ 100 = 0x2b78063 := by cases δ <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem wide104 (δ : Preset) : isRVC (half δ 104) = false := by cases δ <;> decide

theorem decode104 (δ : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 104 (readAt 17 15 168) := by
  have h : word δ 104 = 0xa87b883 := by cases δ <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem wide108 (δ : Preset) : isRVC (half δ 108) = false := by cases δ <;> decide

theorem decode108 (δ : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 108 (.Make_instruction_I (.ITYPE (2,.Regidx 17,.Regidx 17,.ANDI))) := by
  have h : word δ 108 = 0x28f893 := by cases δ <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem wide112 (δ : Preset) : isRVC (half δ 112) = false := by cases δ <;> decide

theorem decode112 (δ : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 112 (br 17 0 20 .BEQ) := by
  have h : word δ 112 = 0x88a63 := by cases δ <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem wide116 (δ : Preset) : isRVC (half δ 116) = false := by cases δ <;> decide

theorem decode116 (δ : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 116 (readAt 17 15 72) := by
  have h : word δ 116 = 0x487b883 := by cases δ <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

end Lantern.Proofs.RISCV64.BoostApplies

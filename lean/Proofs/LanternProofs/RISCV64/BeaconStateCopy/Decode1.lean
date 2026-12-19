import LanternProofs.RISCV64.BeaconStateCopy.Program

noncomputable section
namespace Lantern.Proofs.RISCV64.BeaconStateCopy

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.BeaconStateCopy
open Lantern.Reference.StateCopySize (Cursor Scan Part tableBytes cap addrPlus addrMinus addrMul addrNat leftShift rightShift notZero)
open Lantern.Proofs.BeaconStateCopy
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
    Dec32 δ m 48 (br 6 0 320 .BEQ) := by
  have h : word δ 48 = 0x14030063#32 := by
    rw [tailWord _ _ (by decide)];decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode52 (δ : Reloc) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 52 (alu 6 10 6 .ADD) := by
  have h : word δ 52 = 0x650333#32 := by
    rw [tailWord _ _ (by decide)];decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode56 (δ : Reloc) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 56 (readAt 28 6 8) := by
  have h : word δ 56 = 0x833e03#32 := by
    rw [tailWord _ _ (by decide)];decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode60 (δ : Reloc) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 60 (readAt 29 13 8) := by
  have h : word δ 60 = 0x86be83#32 := by
    rw [tailWord _ _ (by decide)];decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode64 (δ : Reloc) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 64 (br 29 0 16 .BEQ) := by
  have h : word δ 64 = 0xe8863#32 := by
    rw [tailWord _ _ (by decide)];decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode68 (δ : Reloc) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 68 (times) := by
  have h : word δ 68 = 0x3de0833#32 := by
    rw [tailWord _ _ (by decide)];decide
  rw [Dec32, h]
  have hb : BitVec.extractLsb' 12 (14 - 12 + 1) 0x3de0833#32 = 0#3 := by decide
  have hop : (encdec_mul_op_backwards 0#3).run m = .ok lantern_store_size.mulOp m := rfl
  unfold ext_decode encdec_backwards times
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_orM, hb, hop,
    run_encdec_reg_ok, run_pause_ok, run_zicfilp_off m b.bare, runM m b,
    Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

theorem decode72 (δ : Reloc) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 72 (addi 7 16 0) := by
  have h : word δ 72 = 0x80393#32 := by
    rw [tailWord _ _ (by decide)];decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode76 (δ : Reloc) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 76 (jump (40)) := by
  have h : word δ 76 = 0x280006f#32 := by
    rw [tailWord _ _ (by decide)];decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode80 (δ : Reloc) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 80 (readAt 6 6 0) := by
  have h : word δ 80 = 0x33303#32 := by
    rw [tailWord _ _ (by decide)];decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode84 (δ : Reloc) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 84 (alu 6 10 6 .ADD) := by
  have h : word δ 84 = 0x650333#32 := by
    rw [tailWord _ _ (by decide)];decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

end Lantern.Proofs.RISCV64.BeaconStateCopy

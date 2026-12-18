import LanternProofs.RISCV64.StateCacheSize.Program
noncomputable section
namespace Lantern.Proofs.RISCV64.StateCacheSize

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.StateCacheSize
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)

open lantern_zero_deltas (csave crestore cimm cmove caddi wideAdd ret auipcInst jalrInst accesses)
variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n : Nat}
  {m b : Lantern.Reference.Memory} {a : Args}

theorem decode0 (d : Reloc) (m : SailMachine) (b : ScalarBoard m) : Dec16 d m 0 (caddi 32 2) := by
  have h : half d 0 = 0x1101#16 := by
    simp (config := {decide := true}) [half,halfAt,linkedByte,bodySize] <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg,
    zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb,
    BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare]
  <;> rfl

theorem decode2 (d : Reloc) (m : SailMachine) (b : ScalarBoard m) : Dec16 d m 2 (csave 2 1) := by
  have h : half d 2 = 0xe806#16 := by
    simp (config := {decide := true}) [half,halfAt,linkedByte,bodySize] <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg,
    zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb,
    BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare]
  <;> rfl

theorem decode4 (d : Reloc) (m : SailMachine) (b : ScalarBoard m) : Dec16 d m 4 (cmove 12 11) := by
  have h : half d 4 = 0x862e#16 := by
    simp (config := {decide := true}) [half,halfAt,linkedByte,bodySize] <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg,
    zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb,
    BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare]
  <;> rfl

theorem decode14 (d : Reloc) (m : SailMachine) (b : ScalarBoard m) : Dec16 d m 14 (cimm 0 13) := by
  have h : half d 14 = 0x4681#16 := by
    simp (config := {decide := true}) [half,halfAt,linkedByte,bodySize] <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg,
    zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb,
    BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare]
  <;> rfl

theorem decode24 (d : Reloc) (m : SailMachine) (b : ScalarBoard m) : Dec16 d m 24 (crestore 2 1) := by
  have h : half d 24 = 0x60c2#16 := by
    simp (config := {decide := true}) [half,halfAt,linkedByte,bodySize] <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg,
    zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb,
    BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare]
  <;> rfl

theorem decode26 (d : Reloc) (m : SailMachine) (b : ScalarBoard m) : Dec16 d m 26 (release) := by
  have h : half d 26 = 0x6105#16 := by
    simp (config := {decide := true}) [half,halfAt,linkedByte,bodySize] <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg,
    zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb,
    BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare]
  <;> rfl

theorem decode28 (d : Reloc) (m : SailMachine) (b : ScalarBoard m) : Dec16 d m 28 (ret) := by
  have h : half d 28 = 0x8082#16 := by
    simp (config := {decide := true}) [half,halfAt,linkedByte,bodySize] <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg,
    zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb,
    BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare]
  <;> rfl

end Lantern.Proofs.RISCV64.StateCacheSize

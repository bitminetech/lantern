import LanternProofs.RISCV64.StateCacheInit.Program
noncomputable section
namespace Lantern.Proofs.RISCV64.StateCacheInit

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.StateCacheInit
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)

open lantern_zero_deltas (csave crestore cimm cmove caddi wideAdd ret auipcInst jalrInst)
variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n : Nat}
  {m b : Lantern.Reference.Memory} {a : Args}

theorem decode0 (d : Reloc) (m : SailMachine) (b : ScalarBoard m) : Dec16 d m 0 (reserve) := by
  have h : half d 0 = 0x7179#16 := by
    simp (config := {decide := true}) [half,halfAt,linkedByte,bodySize] <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg,
    zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb,
    BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare]
  <;> rfl

theorem decode2 (d : Reloc) (m : SailMachine) (b : ScalarBoard m) : Dec16 d m 2 (csave 4 1) := by
  have h : half d 2 = 0xf006#16 := by
    simp (config := {decide := true}) [half,halfAt,linkedByte,bodySize] <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg,
    zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb,
    BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare]
  <;> rfl

theorem decode4 (d : Reloc) (m : SailMachine) (b : ScalarBoard m) : Dec16 d m 4 (csave 0 10) := by
  have h : half d 4 = 0xe02a#16 := by
    simp (config := {decide := true}) [half,halfAt,linkedByte,bodySize] <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg,
    zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb,
    BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare]
  <;> rfl

theorem decode6 (d : Reloc) (m : SailMachine) (b : ScalarBoard m) : Dec16 d m 6 (csave 1 11) := by
  have h : half d 6 = 0xe42e#16 := by
    simp (config := {decide := true}) [half,halfAt,linkedByte,bodySize] <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg,
    zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb,
    BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare]
  <;> rfl

theorem decode16 (d : Reloc) (m : SailMachine) (b : ScalarBoard m) : Dec16 d m 16 (point) := by
  have h : half d 16 = 0x810#16 := by
    simp (config := {decide := true}) [half,halfAt,linkedByte,bodySize] <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg,
    zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb,
    BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare]
  <;> rfl

theorem decode18 (d : Reloc) (m : SailMachine) (b : ScalarBoard m) : Dec16 d m 18 (cimm 0 13) := by
  have h : half d 18 = 0x4681#16 := by
    simp (config := {decide := true}) [half,halfAt,linkedByte,bodySize] <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg,
    zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb,
    BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare]
  <;> rfl

theorem decode28 (d : Reloc) (m : SailMachine) (b : ScalarBoard m) : Dec16 d m 28 (crestore 0 10) := by
  have h : half d 28 = 0x6502#16 := by
    simp (config := {decide := true}) [half,halfAt,linkedByte,bodySize] <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg,
    zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb,
    BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare]
  <;> rfl

theorem decode30 (d : Reloc) (m : SailMachine) (b : ScalarBoard m) : Dec16 d m 30 (crestore 1 11) := by
  have h : half d 30 = 0x65a2#16 := by
    simp (config := {decide := true}) [half,halfAt,linkedByte,bodySize] <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg,
    zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb,
    BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare]
  <;> rfl

theorem decode36 (d : Reloc) (m : SailMachine) (b : ScalarBoard m) : Dec16 d m 36 (crestore 2 6) := by
  have h : half d 36 = 0x6342#16 := by
    simp (config := {decide := true}) [half,halfAt,linkedByte,bodySize] <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg,
    zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb,
    BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare]
  <;> rfl

theorem decode66 (d : Reloc) (m : SailMachine) (b : ScalarBoard m) : Dec16 d m 66 (point) := by
  have h : half d 66 = 0x810#16 := by
    simp (config := {decide := true}) [half,halfAt,linkedByte,bodySize] <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg,
    zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb,
    BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare]
  <;> rfl

theorem decode76 (d : Reloc) (m : SailMachine) (b : ScalarBoard m) : Dec16 d m 76 (crestore 4 1) := by
  have h : half d 76 = 0x7082#16 := by
    simp (config := {decide := true}) [half,halfAt,linkedByte,bodySize] <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg,
    zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb,
    BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare]
  <;> rfl

theorem decode78 (d : Reloc) (m : SailMachine) (b : ScalarBoard m) : Dec16 d m 78 (release) := by
  have h : half d 78 = 0x6145#16 := by
    simp (config := {decide := true}) [half,halfAt,linkedByte,bodySize] <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg,
    zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb,
    BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare]
  <;> rfl

theorem decode80 (d : Reloc) (m : SailMachine) (b : ScalarBoard m) : Dec16 d m 80 (ret) := by
  have h : half d 80 = 0x8082#16 := by
    simp (config := {decide := true}) [half,halfAt,linkedByte,bodySize] <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg,
    zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb,
    BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare]
  <;> rfl

theorem decode82 (d : Reloc) (m : SailMachine) (b : ScalarBoard m) : Dec16 d m 82 (cimm 1 10) := by
  have h : half d 82 = 0x4505#16 := by
    simp (config := {decide := true}) [half,halfAt,linkedByte,bodySize] <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg,
    zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb,
    BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare]
  <;> rfl

theorem decode84 (d : Reloc) (m : SailMachine) (b : ScalarBoard m) : Dec16 d m 84 (crestore 4 1) := by
  have h : half d 84 = 0x7082#16 := by
    simp (config := {decide := true}) [half,halfAt,linkedByte,bodySize] <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg,
    zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb,
    BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare]
  <;> rfl

theorem decode86 (d : Reloc) (m : SailMachine) (b : ScalarBoard m) : Dec16 d m 86 (release) := by
  have h : half d 86 = 0x6145#16 := by
    simp (config := {decide := true}) [half,halfAt,linkedByte,bodySize] <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg,
    zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb,
    BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare]
  <;> rfl

theorem decode88 (d : Reloc) (m : SailMachine) (b : ScalarBoard m) : Dec16 d m 88 (ret) := by
  have h : half d 88 = 0x8082#16 := by
    simp (config := {decide := true}) [half,halfAt,linkedByte,bodySize] <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg,
    zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb,
    BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare]
  <;> rfl

end Lantern.Proofs.RISCV64.StateCacheInit

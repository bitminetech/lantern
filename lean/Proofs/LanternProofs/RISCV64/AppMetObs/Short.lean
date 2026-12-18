import LanternProofs.RISCV64.AppMetObs.Program
noncomputable section
namespace Lantern.Proofs.RISCV64.AppMetObs

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.AppMetObs
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)

open lantern_zero_deltas (csave crestore cimm cmove caddi wideAdd ret auipcInst jalrInst accesses)
variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n : Nat}
  {m b : Lantern.Reference.Memory} {a : Args}

theorem decode0 (d : Reloc) (m : SailMachine) (b : ScalarBoard m) : Dec16 d m 0 (caddi 48 2) := by
  have h : half d 0 = 0x1141#16 := by
    simp (config := {decide := true}) [half,halfAt,linkedByte,bodySize] <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg,
    zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb,
    BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare]
  <;> rfl

theorem decode2 (d : Reloc) (m : SailMachine) (b : ScalarBoard m) : Dec16 d m 2 (csave 0 1) := by
  have h : half d 2 = 0xe006#16 := by
    simp (config := {decide := true}) [half,halfAt,linkedByte,bodySize] <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg,
    zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb,
    BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare]
  <;> rfl

theorem decode12 (d : Reloc) (m : SailMachine) (b : ScalarBoard m) : Dec16 d m 12 (crestore 0 1) := by
  have h : half d 12 = 0x6082#16 := by
    simp (config := {decide := true}) [half,halfAt,linkedByte,bodySize] <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg,
    zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb,
    BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare]
  <;> rfl

theorem decode14 (d : Reloc) (m : SailMachine) (b : ScalarBoard m) : Dec16 d m 14 (caddi 16 2) := by
  have h : half d 14 = 0x0141#16 := by
    simp (config := {decide := true}) [half,halfAt,linkedByte,bodySize] <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg,
    zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb,
    BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare]
  <;> rfl

theorem decode16 (d : Reloc) (m : SailMachine) (b : ScalarBoard m) : Dec16 d m 16 (ret) := by
  have h : half d 16 = 0x8082#16 := by
    simp (config := {decide := true}) [half,halfAt,linkedByte,bodySize] <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg,
    zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb,
    BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare]
  <;> rfl

end Lantern.Proofs.RISCV64.AppMetObs

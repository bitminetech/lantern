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

theorem decode32 (d : Reloc) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 d m 32 (SrLayout.readAt 5 11 0) := by
  have h : word d 32 = 0x5b283#32 := by
    simp (config := {decide := true}) [word,wordAt,linkedByte,bodySize] <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode38 (d : Reloc) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 d m 38 (br 5 6 44 .BLTU) := by
  have h : word d 38 = 0x262e663#32 := by
    simp (config := {decide := true}) [word,wordAt,linkedByte,bodySize] <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode42 (d : Reloc) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 d m 42 (SrLayout.readAt 5 10 0) := by
  have h : word d 42 = 0x53283#32 := by
    simp (config := {decide := true}) [word,wordAt,linkedByte,bodySize] <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode46 (d : Reloc) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 d m 46 (SrLayout.publish 5 11 8) := by
  have h : word d 46 = 0x55b423#32 := by
    simp (config := {decide := true}) [word,wordAt,linkedByte,bodySize] <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode50 (d : Reloc) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 d m 50 (SrLayout.publish 0 11 16) := by
  have h : word d 50 = 0x5b823#32 := by
    simp (config := {decide := true}) [word,wordAt,linkedByte,bodySize] <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode54 (d : Reloc) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 d m 54 (wideAdd 24 11 13) := by
  have h : word d 54 = 0x1858693#32 := by
    simp (config := {decide := true}) [word,wordAt,linkedByte,bodySize] <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

end Lantern.Proofs.RISCV64.StateCacheInit

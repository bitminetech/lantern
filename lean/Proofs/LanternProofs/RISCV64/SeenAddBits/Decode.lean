import LanternProofs.RISCV64.SeenAddBits.Program

noncomputable section
namespace Lantern.Proofs.RISCV64.SeenAddBits

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.SeenAddBits
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br mulOp mulhuOp)
open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)


variable {canRead : Addr → Nat → Bool} {p : Preset}
private theorem runM (m : SailMachine) (b : ScalarBoard m) :
    (currentlyEnabled .Ext_M).run m = .ok true m := by
  rw [currentlyEnabled.eq_def]
  have hm : _get_Misa_M 0x800000000014112d#64 = 1#1 := by decide
  simp [hartSupports, run_andM, run_map, run_readRegister m b.misa, hm] <;> rfl


abbrev i0 : instruction := readAt 6 10 32
abbrev i4 : instruction := readAt 5 10 24
abbrev i8 : instruction := .Make_instruction_C (.C_ADD (.Regidx 5,.Regidx 10))
abbrev i10 : instruction := addi 7 0 320
abbrev i14 : instruction := .Make_instruction_M (.MUL (.Regidx 7,.Regidx 6,.Regidx 7,mulOp))
abbrev i18 : instruction := .Make_instruction_C (.C_ADD (.Regidx 5,.Regidx 7))
abbrev i20 : instruction := .Make_instruction_C (.C_ADDI (1,.Regidx 6))
abbrev i22 : instruction := publish 6 10 32
abbrev i26 : instruction := readAt 7 11 0
abbrev i30 : instruction := publish 7 5 0
abbrev i34 : instruction := readAt 7 12 0
abbrev i38 : instruction := publish 7 5 8
abbrev i42 : instruction := readAt 7 12 8
abbrev i46 : instruction := publish 7 5 16
abbrev i50 : instruction := readAt 7 12 16
abbrev i54 : instruction := publish 7 5 24
abbrev i58 : instruction := readAt 7 12 24
abbrev i62 : instruction := publish 7 5 32
abbrev i66 : instruction := readAt 7 11 8
abbrev i70 : instruction := publish 7 5 40
abbrev i74 : instruction := readAt 7 11 16
abbrev i78 : instruction := publish 7 5 48
abbrev i82 : instruction := readAt 7 11 24
abbrev i86 : instruction := publish 7 5 56
abbrev i90 : instruction := .Make_instruction_C (.C_ADDI (7,.Regidx 7))
abbrev i92 : instruction := shift 7 7 3 .SRLI
abbrev i96 : instruction := .Make_instruction_C (.C_LI (0,.Regidx 6))
abbrev i98 : instruction := addi 30 0 256
abbrev i102 : instruction := .Make_instruction_C (.C_LI (0,.Regidx 28))
abbrev i104 : instruction := br 6 7 12 .BGEU
abbrev i108 : instruction := alu 29 13 6 .ADD
abbrev i112 : instruction := .Make_instruction_L (.LOAD (0,.Regidx 29,.Regidx 28,true,1))
abbrev i116 : instruction := alu 29 5 6 .ADD
abbrev i120 : instruction := .Make_instruction_S (.STORE (64,.Regidx 28,.Regidx 29,1))
abbrev i124 : instruction := .Make_instruction_C (.C_ADDI (1,.Regidx 6))
abbrev i126 : instruction := br 6 30 (-24) .BLTU
abbrev i130 : instruction := .Make_instruction_C (.C_LI (0,.Regidx 10))
abbrev i132 : instruction := .Make_instruction_C (.C_JR (.Regidx 1))

theorem decode0 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 0 i0 := by
  have h : word p 0 = 0x2053303#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode4 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 4 i4 := by
  have h : word p 4 = 0x1853283#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode8 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m 8 i8 := by
  have h : half p 8 = 0x92aa#16 := by cases p <;> decide
  rw [Dec16, h]
  have r1 : (regidx.Regidx 1#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r5 : (regidx.Regidx 5#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r6 : (regidx.Regidx 6#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r7 : (regidx.Regidx 7#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r10 : (regidx.Regidx 10#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r11 : (regidx.Regidx 11#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r13 : (regidx.Regidx 13#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r12 : (regidx.Regidx 12#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r14 : (regidx.Regidx 14#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r16 : (regidx.Regidx 16#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r15 : (regidx.Regidx 15#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r17 : (regidx.Regidx 17#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r28 : (regidx.Regidx 28#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,r1,r5,r6,r7,r10,r11,r13,r7,r28,r12,r14,r15,r16,r17,encdec_creg_backwards] <;> rfl


theorem decode10 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 10 i10 := by
  have h : word p 10 = 0x14000393#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode14 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 14 i14 := by
  have h : word p 14 = 0x27303b3#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode18 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m 18 i18 := by
  have h : half p 18 = 0x929e#16 := by cases p <;> decide
  rw [Dec16, h]
  have r1 : (regidx.Regidx 1#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r5 : (regidx.Regidx 5#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r6 : (regidx.Regidx 6#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r7 : (regidx.Regidx 7#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r10 : (regidx.Regidx 10#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r11 : (regidx.Regidx 11#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r13 : (regidx.Regidx 13#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r12 : (regidx.Regidx 12#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r14 : (regidx.Regidx 14#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r16 : (regidx.Regidx 16#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r15 : (regidx.Regidx 15#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r17 : (regidx.Regidx 17#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r28 : (regidx.Regidx 28#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,r1,r5,r6,r7,r10,r11,r13,r7,r28,r12,r14,r15,r16,r17,encdec_creg_backwards] <;> rfl


theorem decode20 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m 20 i20 := by
  have h : half p 20 = 0x305#16 := by cases p <;> decide
  rw [Dec16, h]
  have r1 : (regidx.Regidx 1#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r5 : (regidx.Regidx 5#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r6 : (regidx.Regidx 6#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r7 : (regidx.Regidx 7#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r10 : (regidx.Regidx 10#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r11 : (regidx.Regidx 11#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r13 : (regidx.Regidx 13#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r12 : (regidx.Regidx 12#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r14 : (regidx.Regidx 14#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r16 : (regidx.Regidx 16#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r15 : (regidx.Regidx 15#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r17 : (regidx.Regidx 17#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r28 : (regidx.Regidx 28#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,r1,r5,r6,r7,r10,r11,r13,r7,r28,r12,r14,r15,r16,r17,encdec_creg_backwards] <;> rfl


theorem decode22 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 22 i22 := by
  have h : word p 22 = 0x2653023#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode26 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 26 i26 := by
  have h : word p 26 = 0x5b383#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode30 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 30 i30 := by
  have h : word p 30 = 0x72b023#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode34 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 34 i34 := by
  have h : word p 34 = 0x63383#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode38 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 38 i38 := by
  have h : word p 38 = 0x72b423#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode42 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 42 i42 := by
  have h : word p 42 = 0x863383#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode46 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 46 i46 := by
  have h : word p 46 = 0x72b823#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode50 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 50 i50 := by
  have h : word p 50 = 0x1063383#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode54 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 54 i54 := by
  have h : word p 54 = 0x72bc23#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode58 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 58 i58 := by
  have h : word p 58 = 0x1863383#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode62 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 62 i62 := by
  have h : word p 62 = 0x272b023#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode66 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 66 i66 := by
  have h : word p 66 = 0x85b383#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode70 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 70 i70 := by
  have h : word p 70 = 0x272b423#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode74 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 74 i74 := by
  have h : word p 74 = 0x105b383#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode78 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 78 i78 := by
  have h : word p 78 = 0x272b823#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode82 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 82 i82 := by
  have h : word p 82 = 0x185b383#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode86 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 86 i86 := by
  have h : word p 86 = 0x272bc23#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode90 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m 90 i90 := by
  have h : half p 90 = 0x39d#16 := by cases p <;> decide
  rw [Dec16, h]
  have r1 : (regidx.Regidx 1#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r5 : (regidx.Regidx 5#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r6 : (regidx.Regidx 6#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r7 : (regidx.Regidx 7#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r10 : (regidx.Regidx 10#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r11 : (regidx.Regidx 11#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r13 : (regidx.Regidx 13#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r12 : (regidx.Regidx 12#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r14 : (regidx.Regidx 14#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r16 : (regidx.Regidx 16#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r15 : (regidx.Regidx 15#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r17 : (regidx.Regidx 17#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r28 : (regidx.Regidx 28#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,r1,r5,r6,r7,r10,r11,r13,r7,r28,r12,r14,r15,r16,r17,encdec_creg_backwards] <;> rfl


theorem decode92 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 92 i92 := by
  have h : word p 92 = 0x33d393#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode96 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m 96 i96 := by
  have h : half p 96 = 0x4301#16 := by cases p <;> decide
  rw [Dec16, h]
  have r1 : (regidx.Regidx 1#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r5 : (regidx.Regidx 5#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r6 : (regidx.Regidx 6#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r7 : (regidx.Regidx 7#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r10 : (regidx.Regidx 10#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r11 : (regidx.Regidx 11#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r13 : (regidx.Regidx 13#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r12 : (regidx.Regidx 12#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r14 : (regidx.Regidx 14#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r16 : (regidx.Regidx 16#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r15 : (regidx.Regidx 15#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r17 : (regidx.Regidx 17#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r28 : (regidx.Regidx 28#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,r1,r5,r6,r7,r10,r11,r13,r7,r28,r12,r14,r15,r16,r17,encdec_creg_backwards] <;> rfl


theorem decode98 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 98 i98 := by
  have h : word p 98 = 0x10000f13#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode102 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m 102 i102 := by
  have h : half p 102 = 0x4e01#16 := by cases p <;> decide
  rw [Dec16, h]
  have r1 : (regidx.Regidx 1#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r5 : (regidx.Regidx 5#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r6 : (regidx.Regidx 6#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r7 : (regidx.Regidx 7#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r10 : (regidx.Regidx 10#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r11 : (regidx.Regidx 11#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r13 : (regidx.Regidx 13#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r12 : (regidx.Regidx 12#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r14 : (regidx.Regidx 14#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r16 : (regidx.Regidx 16#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r15 : (regidx.Regidx 15#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r17 : (regidx.Regidx 17#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r28 : (regidx.Regidx 28#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,r1,r5,r6,r7,r10,r11,r13,r7,r28,r12,r14,r15,r16,r17,encdec_creg_backwards] <;> rfl


theorem decode104 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 104 i104 := by
  have h : word p 104 = 0x737663#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode108 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 108 i108 := by
  have h : word p 108 = 0x668eb3#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode112 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 112 i112 := by
  have h : word p 112 = 0xece03#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode116 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 116 i116 := by
  have h : word p 116 = 0x628eb3#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode120 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 120 i120 := by
  have h : word p 120 = 0x5ce8023#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode124 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m 124 i124 := by
  have h : half p 124 = 0x305#16 := by cases p <;> decide
  rw [Dec16, h]
  have r1 : (regidx.Regidx 1#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r5 : (regidx.Regidx 5#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r6 : (regidx.Regidx 6#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r7 : (regidx.Regidx 7#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r10 : (regidx.Regidx 10#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r11 : (regidx.Regidx 11#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r13 : (regidx.Regidx 13#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r12 : (regidx.Regidx 12#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r14 : (regidx.Regidx 14#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r16 : (regidx.Regidx 16#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r15 : (regidx.Regidx 15#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r17 : (regidx.Regidx 17#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r28 : (regidx.Regidx 28#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,r1,r5,r6,r7,r10,r11,r13,r7,r28,r12,r14,r15,r16,r17,encdec_creg_backwards] <;> rfl


theorem decode126 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 126 i126 := by
  have h : word p 126 = 0xffe364e3#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode130 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m 130 i130 := by
  have h : half p 130 = 0x4501#16 := by cases p <;> decide
  rw [Dec16, h]
  have r1 : (regidx.Regidx 1#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r5 : (regidx.Regidx 5#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r6 : (regidx.Regidx 6#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r7 : (regidx.Regidx 7#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r10 : (regidx.Regidx 10#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r11 : (regidx.Regidx 11#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r13 : (regidx.Regidx 13#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r12 : (regidx.Regidx 12#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r14 : (regidx.Regidx 14#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r16 : (regidx.Regidx 16#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r15 : (regidx.Regidx 15#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r17 : (regidx.Regidx 17#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r28 : (regidx.Regidx 28#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,r1,r5,r6,r7,r10,r11,r13,r7,r28,r12,r14,r15,r16,r17,encdec_creg_backwards] <;> rfl


theorem decode132 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m 132 i132 := by
  have h : half p 132 = 0x8082#16 := by cases p <;> decide
  rw [Dec16, h]
  have r1 : (regidx.Regidx 1#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r5 : (regidx.Regidx 5#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r6 : (regidx.Regidx 6#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r7 : (regidx.Regidx 7#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r10 : (regidx.Regidx 10#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r11 : (regidx.Regidx 11#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r13 : (regidx.Regidx 13#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r12 : (regidx.Regidx 12#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r14 : (regidx.Regidx 14#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r16 : (regidx.Regidx 16#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r15 : (regidx.Regidx 15#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r17 : (regidx.Regidx 17#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r28 : (regidx.Regidx 28#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,r1,r5,r6,r7,r10,r11,r13,r7,r28,r12,r14,r15,r16,r17,encdec_creg_backwards] <;> rfl

end Lantern.Proofs.RISCV64.SeenAddBits

import LanternProofs.RISCV64.SeenIndex.Program

noncomputable section
namespace Lantern.Proofs.RISCV64.SeenIndex

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.SeenIndex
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


abbrev i0 : instruction := .Make_instruction_C (.C_LD (11,.Cregidx 2,.Cregidx 3))
abbrev i2 : instruction := .Make_instruction_C (.C_LD (10,.Cregidx 2,.Cregidx 4))
abbrev i4 : instruction := .Make_instruction_C (.C_ADD (.Regidx 12,.Regidx 10))
abbrev i6 : instruction := .Make_instruction_C (.C_LI (0,.Regidx 13))
abbrev i8 : instruction := br 13 11 18 .BGEU
abbrev i12 : instruction := shift 5 13 2 .SLLI
abbrev i16 : instruction := .Make_instruction_C (.C_ADD (.Regidx 5,.Regidx 12))
abbrev i18 : instruction := .Make_instruction_S (.STORE (0,.Regidx 0,.Regidx 5,4))
abbrev i22 : instruction := .Make_instruction_C (.C_ADDI (1,.Regidx 13))
abbrev i24 : instruction := .Make_instruction_C (.C_J (-8))
abbrev i26 : instruction := .Make_instruction_C (.C_ADDI (-1,.Regidx 11))
abbrev i28 : instruction := .Make_instruction_C (.C_LD (2,.Cregidx 2,.Cregidx 6))
abbrev i30 : instruction := .Make_instruction_C (.C_LD (1,.Cregidx 2,.Cregidx 5))
abbrev i32 : instruction := .Make_instruction_C (.C_ADD (.Regidx 13,.Regidx 10))
abbrev i34 : instruction := .Make_instruction_U (.UTYPE (0x9e378#20, .Regidx 17, .LUI))
abbrev i38 : instruction := addi 17 17 (-1615)
abbrev i42 : instruction := .Make_instruction_C (.C_LI (0,.Regidx 15))
abbrev i44 : instruction := br 15 14 80 .BGEU
abbrev i48 : instruction := .Make_instruction_C (.C_ADDI (1,.Regidx 15))
abbrev i50 : instruction := readAt 16 13 0
abbrev i54 : instruction := readAt 5 13 24
abbrev i58 : instruction := .Make_instruction_M (.MUL (.Regidx 17,.Regidx 16,.Regidx 16,mulOp))
abbrev i62 : instruction := .Make_instruction_C (.C_ADD (.Regidx 16,.Regidx 5))
abbrev i64 : instruction := readAt 5 13 16
abbrev i68 : instruction := .Make_instruction_M (.MUL (.Regidx 17,.Regidx 16,.Regidx 16,mulOp))
abbrev i72 : instruction := .Make_instruction_C (.C_ADD (.Regidx 16,.Regidx 5))
abbrev i74 : instruction := readAt 5 13 8
abbrev i78 : instruction := .Make_instruction_M (.MUL (.Regidx 17,.Regidx 16,.Regidx 16,mulOp))
abbrev i82 : instruction := .Make_instruction_C (.C_ADD (.Regidx 16,.Regidx 5))
abbrev i84 : instruction := shift 5 16 29 .SRLI
abbrev i88 : instruction := alu 16 16 5 .XOR
abbrev i92 : instruction := alu 16 16 11 .AND
abbrev i96 : instruction := shift 5 16 2 .SLLI
abbrev i100 : instruction := .Make_instruction_C (.C_ADD (.Regidx 5,.Regidx 12))
abbrev i102 : instruction := .Make_instruction_L (.LOAD (0,.Regidx 5,.Regidx 6,true,4))
abbrev i106 : instruction := br 6 0 8 .BEQ
abbrev i110 : instruction := .Make_instruction_C (.C_ADDI (1,.Regidx 16))
abbrev i112 : instruction := .Make_instruction_C (.C_J (-10))
abbrev i114 : instruction := .Make_instruction_S (.STORE (0,.Regidx 15,.Regidx 5,4))
abbrev i118 : instruction := addi 13 13 32
abbrev i122 : instruction := .Make_instruction_C (.C_J (-39))
abbrev i124 : instruction := .Make_instruction_C (.C_LI (0,.Regidx 10))
abbrev i126 : instruction := .Make_instruction_C (.C_JR (.Regidx 1))

theorem decode0 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m 0 i0 := by
  have h : half p 0 = 0x6d2c#16 := by cases p <;> decide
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
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,r1,r5,r6,r7,r10,r11,r13,r12,r14,r15,r16,r17,encdec_creg_backwards] <;> rfl


theorem decode2 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m 2 i2 := by
  have h : half p 2 = 0x6930#16 := by cases p <;> decide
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
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,r1,r5,r6,r7,r10,r11,r13,r12,r14,r15,r16,r17,encdec_creg_backwards] <;> rfl


theorem decode4 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m 4 i4 := by
  have h : half p 4 = 0x962a#16 := by cases p <;> decide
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
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,r1,r5,r6,r7,r10,r11,r13,r12,r14,r15,r16,r17,encdec_creg_backwards] <;> rfl


theorem decode6 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m 6 i6 := by
  have h : half p 6 = 0x4681#16 := by cases p <;> decide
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
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,r1,r5,r6,r7,r10,r11,r13,r12,r14,r15,r16,r17,encdec_creg_backwards] <;> rfl


theorem decode8 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 8 i8 := by
  have h : word p 8 = 0xb6f963#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode12 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 12 i12 := by
  have h : word p 12 = 0x269293#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode16 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m 16 i16 := by
  have h : half p 16 = 0x92b2#16 := by cases p <;> decide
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
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,r1,r5,r6,r7,r10,r11,r13,r12,r14,r15,r16,r17,encdec_creg_backwards] <;> rfl


theorem decode18 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 18 i18 := by
  have h : word p 18 = 0x2a023#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode22 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m 22 i22 := by
  have h : half p 22 = 0x685#16 := by cases p <;> decide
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
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,r1,r5,r6,r7,r10,r11,r13,r12,r14,r15,r16,r17,encdec_creg_backwards] <;> rfl


theorem decode24 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m 24 i24 := by
  have h : half p 24 = 0xbfc5#16 := by cases p <;> decide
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
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,r1,r5,r6,r7,r10,r11,r13,r12,r14,r15,r16,r17,encdec_creg_backwards] <;> rfl


theorem decode26 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m 26 i26 := by
  have h : half p 26 = 0x15fd#16 := by cases p <;> decide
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
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,r1,r5,r6,r7,r10,r11,r13,r12,r14,r15,r16,r17,encdec_creg_backwards] <;> rfl


theorem decode28 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m 28 i28 := by
  have h : half p 28 = 0x6918#16 := by cases p <;> decide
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
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,r1,r5,r6,r7,r10,r11,r13,r12,r14,r15,r16,r17,encdec_creg_backwards] <;> rfl


theorem decode30 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m 30 i30 := by
  have h : half p 30 = 0x6514#16 := by cases p <;> decide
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
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,r1,r5,r6,r7,r10,r11,r13,r12,r14,r15,r16,r17,encdec_creg_backwards] <;> rfl


theorem decode32 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m 32 i32 := by
  have h : half p 32 = 0x96aa#16 := by cases p <;> decide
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
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,r1,r5,r6,r7,r10,r11,r13,r12,r14,r15,r16,r17,encdec_creg_backwards] <;> rfl


theorem decode34 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 34 i34 := by
  have h : word p 34 = 0x9e3788b7#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode38 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 38 i38 := by
  have h : word p 38 = 0x9b188893#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode42 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m 42 i42 := by
  have h : half p 42 = 0x4781#16 := by cases p <;> decide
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
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,r1,r5,r6,r7,r10,r11,r13,r12,r14,r15,r16,r17,encdec_creg_backwards] <;> rfl


theorem decode44 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 44 i44 := by
  have h : word p 44 = 0x4e7f863#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode48 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m 48 i48 := by
  have h : half p 48 = 0x785#16 := by cases p <;> decide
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
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,r1,r5,r6,r7,r10,r11,r13,r12,r14,r15,r16,r17,encdec_creg_backwards] <;> rfl


theorem decode50 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 50 i50 := by
  have h : word p 50 = 0x6b803#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode54 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 54 i54 := by
  have h : word p 54 = 0x186b283#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode58 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 58 i58 := by
  have h : word p 58 = 0x3180833#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode62 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m 62 i62 := by
  have h : half p 62 = 0x9816#16 := by cases p <;> decide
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
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,r1,r5,r6,r7,r10,r11,r13,r12,r14,r15,r16,r17,encdec_creg_backwards] <;> rfl


theorem decode64 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 64 i64 := by
  have h : word p 64 = 0x106b283#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode68 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 68 i68 := by
  have h : word p 68 = 0x3180833#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode72 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m 72 i72 := by
  have h : half p 72 = 0x9816#16 := by cases p <;> decide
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
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,r1,r5,r6,r7,r10,r11,r13,r12,r14,r15,r16,r17,encdec_creg_backwards] <;> rfl


theorem decode74 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 74 i74 := by
  have h : word p 74 = 0x86b283#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode78 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 78 i78 := by
  have h : word p 78 = 0x3180833#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode82 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m 82 i82 := by
  have h : half p 82 = 0x9816#16 := by cases p <;> decide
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
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,r1,r5,r6,r7,r10,r11,r13,r12,r14,r15,r16,r17,encdec_creg_backwards] <;> rfl


theorem decode84 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 84 i84 := by
  have h : word p 84 = 0x1d85293#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode88 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 88 i88 := by
  have h : word p 88 = 0x584833#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode92 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 92 i92 := by
  have h : word p 92 = 0xb87833#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode96 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 96 i96 := by
  have h : word p 96 = 0x281293#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode100 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m 100 i100 := by
  have h : half p 100 = 0x92b2#16 := by cases p <;> decide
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
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,r1,r5,r6,r7,r10,r11,r13,r12,r14,r15,r16,r17,encdec_creg_backwards] <;> rfl


theorem decode102 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 102 i102 := by
  have h : word p 102 = 0x2e303#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode106 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 106 i106 := by
  have h : word p 106 = 0x30463#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode110 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m 110 i110 := by
  have h : half p 110 = 0x805#16 := by cases p <;> decide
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
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,r1,r5,r6,r7,r10,r11,r13,r12,r14,r15,r16,r17,encdec_creg_backwards] <;> rfl


theorem decode112 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m 112 i112 := by
  have h : half p 112 = 0xb7f5#16 := by cases p <;> decide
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
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,r1,r5,r6,r7,r10,r11,r13,r12,r14,r15,r16,r17,encdec_creg_backwards] <;> rfl


theorem decode114 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 114 i114 := by
  have h : word p 114 = 0xf2a023#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode118 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 118 i118 := by
  have h : word p 118 = 0x2068693#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode122 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m 122 i122 := by
  have h : half p 122 = 0xbf4d#16 := by cases p <;> decide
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
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,r1,r5,r6,r7,r10,r11,r13,r12,r14,r15,r16,r17,encdec_creg_backwards] <;> rfl


theorem decode124 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m 124 i124 := by
  have h : half p 124 = 0x4501#16 := by cases p <;> decide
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
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,r1,r5,r6,r7,r10,r11,r13,r12,r14,r15,r16,r17,encdec_creg_backwards] <;> rfl


theorem decode126 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m 126 i126 := by
  have h : half p 126 = 0x8082#16 := by cases p <;> decide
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
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,r1,r5,r6,r7,r10,r11,r13,r12,r14,r15,r16,r17,encdec_creg_backwards] <;> rfl

end Lantern.Proofs.RISCV64.SeenIndex

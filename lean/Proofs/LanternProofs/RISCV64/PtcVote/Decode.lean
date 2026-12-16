import LanternProofs.RISCV64.PtcVote.Program

noncomputable section
namespace Lantern.Proofs.RISCV64.PtcVote

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.PtcVote
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br mulOp mulhuOp)
open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)

private theorem runM (m : SailMachine) (b : ScalarBoard m) :
    (currentlyEnabled .Ext_M).run m = .ok true m := by
  rw [currentlyEnabled.eq_def]
  have hm : _get_Misa_M 0x800000000014112d#64 = 1#1 := by decide
  simp [hartSupports, run_andM, run_map, run_readRegister m b.misa, hm] <;> rfl



abbrev octet (n : Nat) : instruction :=
  .Make_instruction_L (.LOAD (BitVec.ofNat 12 n,.Regidx 7,.Regidx 30,true,1))
abbrev emitByte (n : Nat) : instruction :=
  .Make_instruction_S (.STORE (BitVec.ofNat 12 n,.Regidx 30,.Regidx 7,1))
abbrev i0 : instruction := .Make_instruction_C (.C_MV (.Regidx 17, .Regidx 13))
abbrev i2 : instruction := .Make_instruction_C (.C_LD (1#5,.Cregidx 4,.Cregidx 5))
abbrev i4 : instruction := .Make_instruction_C (.C_LD (2#5,.Cregidx 4,.Cregidx 6))
abbrev i6 : instruction := .Make_instruction_C (.C_LD (3#5,.Cregidx 4,.Cregidx 7))
abbrev i8 : instruction := .Make_instruction_C (.C_LD (0#5,.Cregidx 4,.Cregidx 4))
abbrev i10 : instruction := .Make_instruction_C (.C_LI (0#6,.Regidx 5))
abbrev i12 : instruction := .Make_instruction_C (.C_LI (0#6,.Regidx 6))
abbrev i16 : instruction := br 5 7 118 .BGEU
abbrev i20 : instruction := shift 7 5 3 .SLLI
abbrev i24 : instruction := .Make_instruction_C (.C_ADD (.Regidx 7,.Regidx 11))
abbrev i26 : instruction := readAt 7 7 0
abbrev i30 : instruction := br 7 12 100 .BNE
abbrev i34 : instruction := .Make_instruction_C (.C_ADDI (1#6,.Regidx 6))
abbrev i36 : instruction := .Make_instruction_C (.C_BEQZ (47#8,.Cregidx 7))
abbrev i38 : instruction := shift 7 5 3 .SRLI
abbrev i42 : instruction := .Make_instruction_C (.C_ADD (.Regidx 7,.Regidx 10))
abbrev i44 : instruction := .Make_instruction_I (.ITYPE (7,.Regidx 5,.Regidx 28,.ANDI))
abbrev i48 : instruction := .Make_instruction_C (.C_LI (1#6,.Regidx 29))
abbrev i50 : instruction := alu 29 29 28 .SLL
abbrev i54 : instruction := .Make_instruction_I (.ITYPE (4095,.Regidx 29,.Regidx 31,.XORI))
abbrev i58 (p : Preset) : instruction := octet (disp p 0)
abbrev i62 : instruction := alu 30 30 29 .OR
abbrev i66 (p : Preset) : instruction := emitByte (disp p 0)
abbrev i70 (p : Preset) : instruction := octet (disp p 2)
abbrev i74 : instruction := alu 30 30 29 .OR
abbrev i78 (p : Preset) : instruction := emitByte (disp p 2)
abbrev i82 (p : Preset) : instruction := octet (disp p 1)
abbrev i86 : instruction := alu 30 30 31 .AND
abbrev i90 : instruction := alu 16 0 13 .SLTU
abbrev i94 : instruction := alu 16 16 28 .SLL
abbrev i98 : instruction := alu 30 30 16 .OR
abbrev i102 (p : Preset) : instruction := emitByte (disp p 1)
abbrev i106 (p : Preset) : instruction := octet (disp p 3)
abbrev i110 : instruction := alu 30 30 31 .AND
abbrev i114 : instruction := alu 16 0 14 .SLTU
abbrev i118 : instruction := alu 16 16 28 .SLL
abbrev i122 : instruction := alu 30 30 16 .OR
abbrev i126 (p : Preset) : instruction := emitByte (disp p 3)
abbrev i130 : instruction := .Make_instruction_C (.C_ADDI (1#6,.Regidx 5))
abbrev i132 (p : Preset) : instruction := .Make_instruction_C (.C_J (if p = .minimal then -59#11 else -60#11))
abbrev i134 : instruction := publish 6 17 0
abbrev i138 : instruction := .Make_instruction_C (.C_LI (0#6,.Regidx 10))
abbrev i140 : instruction := .Make_instruction_C (.C_JR (.Regidx 1))

theorem decode0 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m 0 (i0) := by
  have h : half p 0 = 0x88b6#16 := by cases p <;> decide
  rw [Dec16, h]
  have r1 : (regidx.Regidx 1#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r5 : (regidx.Regidx 5#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r6 : (regidx.Regidx 6#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r7 : (regidx.Regidx 7#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r10 : (regidx.Regidx 10#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r11 : (regidx.Regidx 11#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r13 : (regidx.Regidx 13#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r17 : (regidx.Regidx 17#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,r1,r5,r6,r7,r10,r11,r13,r17,encdec_creg_backwards] <;> rfl

theorem decode2 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m 2 (i2) := by
  have h : half p 2 = 0x6614#16 := by cases p <;> decide
  rw [Dec16, h]
  have r1 : (regidx.Regidx 1#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r5 : (regidx.Regidx 5#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r6 : (regidx.Regidx 6#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r7 : (regidx.Regidx 7#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r10 : (regidx.Regidx 10#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r11 : (regidx.Regidx 11#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r13 : (regidx.Regidx 13#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r17 : (regidx.Regidx 17#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,r1,r5,r6,r7,r10,r11,r13,r17,encdec_creg_backwards] <;> rfl

theorem decode4 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m 4 (i4) := by
  have h : half p 4 = 0x6a18#16 := by cases p <;> decide
  rw [Dec16, h]
  have r1 : (regidx.Regidx 1#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r5 : (regidx.Regidx 5#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r6 : (regidx.Regidx 6#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r7 : (regidx.Regidx 7#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r10 : (regidx.Regidx 10#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r11 : (regidx.Regidx 11#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r13 : (regidx.Regidx 13#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r17 : (regidx.Regidx 17#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,r1,r5,r6,r7,r10,r11,r13,r17,encdec_creg_backwards] <;> rfl

theorem decode6 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m 6 (i6) := by
  have h : half p 6 = 0x6e1c#16 := by cases p <;> decide
  rw [Dec16, h]
  have r1 : (regidx.Regidx 1#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r5 : (regidx.Regidx 5#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r6 : (regidx.Regidx 6#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r7 : (regidx.Regidx 7#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r10 : (regidx.Regidx 10#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r11 : (regidx.Regidx 11#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r13 : (regidx.Regidx 13#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r17 : (regidx.Regidx 17#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,r1,r5,r6,r7,r10,r11,r13,r17,encdec_creg_backwards] <;> rfl

theorem decode8 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m 8 (i8) := by
  have h : half p 8 = 0x6210#16 := by cases p <;> decide
  rw [Dec16, h]
  have r1 : (regidx.Regidx 1#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r5 : (regidx.Regidx 5#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r6 : (regidx.Regidx 6#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r7 : (regidx.Regidx 7#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r10 : (regidx.Regidx 10#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r11 : (regidx.Regidx 11#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r13 : (regidx.Regidx 13#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r17 : (regidx.Regidx 17#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,r1,r5,r6,r7,r10,r11,r13,r17,encdec_creg_backwards] <;> rfl

theorem decode10 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m 10 (i10) := by
  have h : half p 10 = 0x4281#16 := by cases p <;> decide
  rw [Dec16, h]
  have r1 : (regidx.Regidx 1#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r5 : (regidx.Regidx 5#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r6 : (regidx.Regidx 6#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r7 : (regidx.Regidx 7#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r10 : (regidx.Regidx 10#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r11 : (regidx.Regidx 11#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r13 : (regidx.Regidx 13#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r17 : (regidx.Regidx 17#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,r1,r5,r6,r7,r10,r11,r13,r17,encdec_creg_backwards] <;> rfl

theorem decode12 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m 12 (i12) := by
  have h : half p 12 = 0x4301#16 := by cases p <;> decide
  rw [Dec16, h]
  have r1 : (regidx.Regidx 1#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r5 : (regidx.Regidx 5#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r6 : (regidx.Regidx 6#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r7 : (regidx.Regidx 7#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r10 : (regidx.Regidx 10#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r11 : (regidx.Regidx 11#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r13 : (regidx.Regidx 13#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r17 : (regidx.Regidx 17#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,r1,r5,r6,r7,r10,r11,r13,r17,encdec_creg_backwards] <;> rfl

theorem decode16 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m (off p 16) (i16) := by
  have h : word p (off p 16) = 0x672fb63#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl


theorem decode20 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m (off p 20) (i20) := by
  have h : word p (off p 20) = 0x329393#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl


theorem decode24 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m (off p 24) (i24) := by
  have h : half p (off p 24) = 0x93ae#16 := by cases p <;> decide
  rw [Dec16, h]
  have r1 : (regidx.Regidx 1#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r5 : (regidx.Regidx 5#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r6 : (regidx.Regidx 6#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r7 : (regidx.Regidx 7#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r10 : (regidx.Regidx 10#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r11 : (regidx.Regidx 11#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r13 : (regidx.Regidx 13#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r17 : (regidx.Regidx 17#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,r1,r5,r6,r7,r10,r11,r13,r17,encdec_creg_backwards] <;> rfl

theorem decode26 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m (off p 26) (i26) := by
  have h : word p (off p 26) = 0x3b383#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl


theorem decode30 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m (off p 30) (i30) := by
  have h : word p (off p 30) = 0x6c39263#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl


theorem decode34 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m (off p 34) (i34) := by
  have h : half p (off p 34) = 0x305#16 := by cases p <;> decide
  rw [Dec16, h]
  have r1 : (regidx.Regidx 1#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r5 : (regidx.Regidx 5#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r6 : (regidx.Regidx 6#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r7 : (regidx.Regidx 7#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r10 : (regidx.Regidx 10#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r11 : (regidx.Regidx 11#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r13 : (regidx.Regidx 13#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r17 : (regidx.Regidx 17#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,r1,r5,r6,r7,r10,r11,r13,r17,encdec_creg_backwards] <;> rfl

theorem decode36 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m (off p 36) (i36) := by
  have h : half p (off p 36) = 0xcfb9#16 := by cases p <;> decide
  rw [Dec16, h]
  have r1 : (regidx.Regidx 1#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r5 : (regidx.Regidx 5#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r6 : (regidx.Regidx 6#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r7 : (regidx.Regidx 7#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r10 : (regidx.Regidx 10#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r11 : (regidx.Regidx 11#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r13 : (regidx.Regidx 13#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r17 : (regidx.Regidx 17#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,r1,r5,r6,r7,r10,r11,r13,r17,encdec_creg_backwards] <;> rfl

theorem decode38 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m (off p 38) (i38) := by
  have h : word p (off p 38) = 0x32d393#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl


theorem decode42 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m (off p 42) (i42) := by
  have h : half p (off p 42) = 0x93aa#16 := by cases p <;> decide
  rw [Dec16, h]
  have r1 : (regidx.Regidx 1#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r5 : (regidx.Regidx 5#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r6 : (regidx.Regidx 6#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r7 : (regidx.Regidx 7#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r10 : (regidx.Regidx 10#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r11 : (regidx.Regidx 11#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r13 : (regidx.Regidx 13#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r17 : (regidx.Regidx 17#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,r1,r5,r6,r7,r10,r11,r13,r17,encdec_creg_backwards] <;> rfl

theorem decode44 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m (off p 44) (i44) := by
  have h : word p (off p 44) = 0x72fe13#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl


theorem decode48 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m (off p 48) (i48) := by
  have h : half p (off p 48) = 0x4e85#16 := by cases p <;> decide
  rw [Dec16, h]
  have r1 : (regidx.Regidx 1#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r5 : (regidx.Regidx 5#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r6 : (regidx.Regidx 6#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r7 : (regidx.Regidx 7#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r10 : (regidx.Regidx 10#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r11 : (regidx.Regidx 11#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r13 : (regidx.Regidx 13#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r17 : (regidx.Regidx 17#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,r1,r5,r6,r7,r10,r11,r13,r17,encdec_creg_backwards] <;> rfl

theorem decode50 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m (off p 50) (i50) := by
  have h : word p (off p 50) = 0x1ce9eb3#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl


theorem decode54 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m (off p 54) (i54) := by
  have h : word p (off p 54) = 0xfffecf93#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl


theorem decode58 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m (off p 58) (i58 p) := by
  have h : word p (off p 58) = 0x1203cf03#32 := by cases p <;> decide
  rw [Dec32, h]
  cases p <;> (
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl)

theorem decode62 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m (off p 62) (i62) := by
  have h : word p (off p 62) = 0x1df6f33#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl


theorem decode66 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m (off p 66) (i66 p) := by
  have h : word p (off p 66) = 0x13e38023#32 := by cases p <;> decide
  rw [Dec32, h]
  cases p <;> (
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl)

theorem decode70 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m (off p 70) (i70 p) := by
  have h : word p (off p 70) = (if p = .minimal then 0x1243cf03#32 else 0x1a03cf03#32) := by cases p <;> decide
  rw [Dec32, h]
  cases p <;> (
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl)

theorem decode74 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m (off p 74) (i74) := by
  have h : word p (off p 74) = 0x1df6f33#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl


theorem decode78 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m (off p 78) (i78 p) := by
  have h : word p (off p 78) = (if p = .minimal then 0x13e38223#32 else 0x1be38023#32) := by cases p <;> decide
  rw [Dec32, h]
  cases p <;> (
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl)

theorem decode82 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m (off p 82) (i82 p) := by
  have h : word p (off p 82) = (if p = .minimal then 0x1223cf03#32 else 0x1603cf03#32) := by cases p <;> decide
  rw [Dec32, h]
  cases p <;> (
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl)

theorem decode86 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m (off p 86) (i86) := by
  have h : word p (off p 86) = 0x1ff7f33#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl


theorem decode90 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m (off p 90) (i90) := by
  have h : word p (off p 90) = 0xd03833#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl


theorem decode94 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m (off p 94) (i94) := by
  have h : word p (off p 94) = 0x1c81833#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl


theorem decode98 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m (off p 98) (i98) := by
  have h : word p (off p 98) = 0x10f6f33#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl


theorem decode102 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m (off p 102) (i102 p) := by
  have h : word p (off p 102) = (if p = .minimal then 0x13e38123#32 else 0x17e38023#32) := by cases p <;> decide
  rw [Dec32, h]
  cases p <;> (
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl)

theorem decode106 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m (off p 106) (i106 p) := by
  have h : word p (off p 106) = (if p = .minimal then 0x1263cf03#32 else 0x1e03cf03#32) := by cases p <;> decide
  rw [Dec32, h]
  cases p <;> (
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl)

theorem decode110 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m (off p 110) (i110) := by
  have h : word p (off p 110) = 0x1ff7f33#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl


theorem decode114 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m (off p 114) (i114) := by
  have h : word p (off p 114) = 0xe03833#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl


theorem decode118 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m (off p 118) (i118) := by
  have h : word p (off p 118) = 0x1c81833#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl


theorem decode122 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m (off p 122) (i122) := by
  have h : word p (off p 122) = 0x10f6f33#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl


theorem decode126 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m (off p 126) (i126 p) := by
  have h : word p (off p 126) = (if p = .minimal then 0x13e38323#32 else 0x1fe38023#32) := by cases p <;> decide
  rw [Dec32, h]
  cases p <;> (
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl)

theorem decode130 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m (off p 130) (i130) := by
  have h : half p (off p 130) = 0x285#16 := by cases p <;> decide
  rw [Dec16, h]
  have r1 : (regidx.Regidx 1#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r5 : (regidx.Regidx 5#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r6 : (regidx.Regidx 6#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r7 : (regidx.Regidx 7#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r10 : (regidx.Regidx 10#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r11 : (regidx.Regidx 11#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r13 : (regidx.Regidx 13#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r17 : (regidx.Regidx 17#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,r1,r5,r6,r7,r10,r11,r13,r17,encdec_creg_backwards] <;> rfl

theorem decode132 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m (off p 132) (i132 p) := by
  have h : half p (off p 132) = (if p = .minimal then 0xb769#16 else 0xb761#16) := by cases p <;> decide
  rw [Dec16, h]
  cases p <;> (
  have r1 : (regidx.Regidx 1#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r5 : (regidx.Regidx 5#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r6 : (regidx.Regidx 6#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r7 : (regidx.Regidx 7#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r10 : (regidx.Regidx 10#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r11 : (regidx.Regidx 11#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r13 : (regidx.Regidx 13#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r17 : (regidx.Regidx 17#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,r1,r5,r6,r7,r10,r11,r13,r17,encdec_creg_backwards] <;> rfl)

theorem decode134 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m (off p 134) (i134) := by
  have h : word p (off p 134) = 0x68b023#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl


theorem decode138 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m (off p 138) (i138) := by
  have h : half p (off p 138) = 0x4501#16 := by cases p <;> decide
  rw [Dec16, h]
  have r1 : (regidx.Regidx 1#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r5 : (regidx.Regidx 5#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r6 : (regidx.Regidx 6#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r7 : (regidx.Regidx 7#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r10 : (regidx.Regidx 10#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r11 : (regidx.Regidx 11#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r13 : (regidx.Regidx 13#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r17 : (regidx.Regidx 17#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,r1,r5,r6,r7,r10,r11,r13,r17,encdec_creg_backwards] <;> rfl

theorem decode140 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m (off p 140) (i140) := by
  have h : half p (off p 140) = 0x8082#16 := by cases p <;> decide
  rw [Dec16, h]
  have r1 : (regidx.Regidx 1#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r5 : (regidx.Regidx 5#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r6 : (regidx.Regidx 6#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r7 : (regidx.Regidx 7#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r10 : (regidx.Regidx 10#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r11 : (regidx.Regidx 11#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r13 : (regidx.Regidx 13#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r17 : (regidx.Regidx 17#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,r1,r5,r6,r7,r10,r11,r13,r17,encdec_creg_backwards] <;> rfl

theorem decode14minimal (m : SailMachine) (b : ScalarBoard m) :
    Dec16 .minimal m 14 (.Make_instruction_C (.C_LI (16#6,.Regidx 7))) := by
  have h : half .minimal 14 = 0x43c1#16 := by decide
  rw [Dec16, h]
  have r1 : (regidx.Regidx 1#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r5 : (regidx.Regidx 5#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r6 : (regidx.Regidx 6#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r7 : (regidx.Regidx 7#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r10 : (regidx.Regidx 10#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r11 : (regidx.Regidx 11#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r13 : (regidx.Regidx 13#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r17 : (regidx.Regidx 17#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,r1,r5,r6,r7,r10,r11,r13,r17,encdec_creg_backwards] <;> rfl

theorem decode14mainnet (m : SailMachine) (b : ScalarBoard m) :
    Dec32 .mainnet m 14 (addi 7 0 512) := by
  have h : word .mainnet 14 = 0x20000393#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

end Lantern.Proofs.RISCV64.PtcVote

import LanternProofs.RISCV64.SeenFindKey.Program

noncomputable section
namespace Lantern.Proofs.RISCV64.SeenFindKey

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.SeenProbe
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


abbrev i0 : instruction := .Make_instruction_U (.UTYPE (0x9e378#20, .Regidx 5, .LUI))
abbrev i4 : instruction := addi 5 5 (-1615)
abbrev i8 : instruction := .Make_instruction_C (.C_LD (0,.Cregidx 3,.Cregidx 7))
abbrev i10 : instruction := .Make_instruction_M (.MUL (.Regidx 5,.Regidx 15,.Regidx 15,mulOp))
abbrev i14 : instruction := .Make_instruction_C (.C_LD (3,.Cregidx 3,.Cregidx 5))
abbrev i16 : instruction := .Make_instruction_C (.C_ADD (.Regidx 15,.Regidx 13))
abbrev i18 : instruction := .Make_instruction_M (.MUL (.Regidx 5,.Regidx 15,.Regidx 15,mulOp))
abbrev i22 : instruction := .Make_instruction_C (.C_LD (2,.Cregidx 3,.Cregidx 5))
abbrev i24 : instruction := .Make_instruction_C (.C_ADD (.Regidx 15,.Regidx 13))
abbrev i26 : instruction := .Make_instruction_M (.MUL (.Regidx 5,.Regidx 15,.Regidx 15,mulOp))
abbrev i30 : instruction := .Make_instruction_C (.C_LD (1,.Cregidx 3,.Cregidx 5))
abbrev i32 : instruction := .Make_instruction_C (.C_ADD (.Regidx 15,.Regidx 13))
abbrev i34 : instruction := shift 6 15 29 .SRLI
abbrev i38 : instruction := alu 15 15 6 .XOR
abbrev i42 : instruction := readAt 6 10 88
abbrev i46 : instruction := .Make_instruction_C (.C_ADDI (-1,.Regidx 6))
abbrev i48 : instruction := .Make_instruction_C (.C_LD (10,.Cregidx 2,.Cregidx 5))
abbrev i50 : instruction := .Make_instruction_C (.C_ADD (.Regidx 13,.Regidx 10))
abbrev i52 : instruction := .Make_instruction_C (.C_LD (1,.Cregidx 2,.Cregidx 6))
abbrev i54 : instruction := .Make_instruction_C (.C_ADD (.Regidx 10,.Regidx 14))
abbrev i56 : instruction := .Make_instruction_C (.C_ADDI (-32,.Regidx 10))
abbrev i58 : instruction := alu 15 15 6 .AND
abbrev i62 : instruction := shift 14 15 2 .SLLI
abbrev i66 : instruction := .Make_instruction_C (.C_ADD (.Regidx 14,.Regidx 13))
abbrev i68 : instruction := .Make_instruction_L (.LOAD (0,.Regidx 14,.Regidx 5,true,4))
abbrev i72 : instruction := br 5 0 62 .BEQ
abbrev i76 : instruction := shift 14 5 5 .SLLI
abbrev i80 : instruction := .Make_instruction_C (.C_ADD (.Regidx 14,.Regidx 10))
abbrev i82 : instruction := readAt 5 11 0
abbrev i86 : instruction := readAt 16 14 0
abbrev i90 : instruction := br 5 16 40 .BNE
abbrev i94 : instruction := readAt 5 11 8
abbrev i98 : instruction := readAt 16 14 8
abbrev i102 : instruction := br 5 16 28 .BNE
abbrev i106 : instruction := readAt 5 11 16
abbrev i110 : instruction := readAt 16 14 16
abbrev i114 : instruction := br 5 16 16 .BNE
abbrev i118 : instruction := readAt 5 11 24
abbrev i122 : instruction := readAt 16 14 24
abbrev i126 : instruction := br 5 16 12 .BEQ
abbrev i130 : instruction := .Make_instruction_C (.C_ADDI (1,.Regidx 15))
abbrev i132 : instruction := .Make_instruction_C (.C_J (-37))
abbrev i134 : instruction := .Make_instruction_C (.C_LI (0,.Regidx 13))
abbrev i136 : instruction := .Make_instruction_C (.C_J 2)
abbrev i138 : instruction := .Make_instruction_C (.C_LI (1,.Regidx 13))
abbrev i140 : instruction := .Make_instruction_C (.C_SD (0,.Cregidx 4,.Cregidx 5))
abbrev i142 : instruction := .Make_instruction_C (.C_LI (0,.Regidx 10))
abbrev i144 : instruction := .Make_instruction_C (.C_JR (.Regidx 1))

theorem decode0 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 0 i0 := by
  have h : word p 0 = 0x9e3782b7#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode4 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 4 i4 := by
  have h : word p 4 = 0x9b128293#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode8 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m 8 i8 := by
  have h : half p 8 = 0x619c#16 := by cases p <;> decide
  rw [Dec16, h]
  have r1 : (regidx.Regidx 1#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r5 : (regidx.Regidx 5#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r6 : (regidx.Regidx 6#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r7 : (regidx.Regidx 7#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r10 : (regidx.Regidx 10#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r11 : (regidx.Regidx 11#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r13 : (regidx.Regidx 13#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r14 : (regidx.Regidx 14#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r15 : (regidx.Regidx 15#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r17 : (regidx.Regidx 17#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,r1,r5,r6,r7,r10,r11,r13,r14,r15,r17,encdec_creg_backwards] <;> rfl


theorem decode10 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 10 i10 := by
  have h : word p 10 = 0x25787b3#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode14 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m 14 i14 := by
  have h : half p 14 = 0x6d94#16 := by cases p <;> decide
  rw [Dec16, h]
  have r1 : (regidx.Regidx 1#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r5 : (regidx.Regidx 5#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r6 : (regidx.Regidx 6#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r7 : (regidx.Regidx 7#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r10 : (regidx.Regidx 10#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r11 : (regidx.Regidx 11#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r13 : (regidx.Regidx 13#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r14 : (regidx.Regidx 14#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r15 : (regidx.Regidx 15#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r17 : (regidx.Regidx 17#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,r1,r5,r6,r7,r10,r11,r13,r14,r15,r17,encdec_creg_backwards] <;> rfl


theorem decode16 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m 16 i16 := by
  have h : half p 16 = 0x97b6#16 := by cases p <;> decide
  rw [Dec16, h]
  have r1 : (regidx.Regidx 1#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r5 : (regidx.Regidx 5#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r6 : (regidx.Regidx 6#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r7 : (regidx.Regidx 7#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r10 : (regidx.Regidx 10#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r11 : (regidx.Regidx 11#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r13 : (regidx.Regidx 13#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r14 : (regidx.Regidx 14#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r15 : (regidx.Regidx 15#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r17 : (regidx.Regidx 17#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,r1,r5,r6,r7,r10,r11,r13,r14,r15,r17,encdec_creg_backwards] <;> rfl


theorem decode18 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 18 i18 := by
  have h : word p 18 = 0x25787b3#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode22 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m 22 i22 := by
  have h : half p 22 = 0x6994#16 := by cases p <;> decide
  rw [Dec16, h]
  have r1 : (regidx.Regidx 1#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r5 : (regidx.Regidx 5#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r6 : (regidx.Regidx 6#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r7 : (regidx.Regidx 7#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r10 : (regidx.Regidx 10#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r11 : (regidx.Regidx 11#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r13 : (regidx.Regidx 13#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r14 : (regidx.Regidx 14#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r15 : (regidx.Regidx 15#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r17 : (regidx.Regidx 17#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,r1,r5,r6,r7,r10,r11,r13,r14,r15,r17,encdec_creg_backwards] <;> rfl


theorem decode24 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m 24 i24 := by
  have h : half p 24 = 0x97b6#16 := by cases p <;> decide
  rw [Dec16, h]
  have r1 : (regidx.Regidx 1#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r5 : (regidx.Regidx 5#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r6 : (regidx.Regidx 6#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r7 : (regidx.Regidx 7#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r10 : (regidx.Regidx 10#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r11 : (regidx.Regidx 11#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r13 : (regidx.Regidx 13#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r14 : (regidx.Regidx 14#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r15 : (regidx.Regidx 15#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r17 : (regidx.Regidx 17#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,r1,r5,r6,r7,r10,r11,r13,r14,r15,r17,encdec_creg_backwards] <;> rfl


theorem decode26 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 26 i26 := by
  have h : word p 26 = 0x25787b3#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode30 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m 30 i30 := by
  have h : half p 30 = 0x6594#16 := by cases p <;> decide
  rw [Dec16, h]
  have r1 : (regidx.Regidx 1#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r5 : (regidx.Regidx 5#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r6 : (regidx.Regidx 6#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r7 : (regidx.Regidx 7#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r10 : (regidx.Regidx 10#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r11 : (regidx.Regidx 11#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r13 : (regidx.Regidx 13#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r14 : (regidx.Regidx 14#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r15 : (regidx.Regidx 15#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r17 : (regidx.Regidx 17#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,r1,r5,r6,r7,r10,r11,r13,r14,r15,r17,encdec_creg_backwards] <;> rfl


theorem decode32 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m 32 i32 := by
  have h : half p 32 = 0x97b6#16 := by cases p <;> decide
  rw [Dec16, h]
  have r1 : (regidx.Regidx 1#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r5 : (regidx.Regidx 5#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r6 : (regidx.Regidx 6#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r7 : (regidx.Regidx 7#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r10 : (regidx.Regidx 10#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r11 : (regidx.Regidx 11#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r13 : (regidx.Regidx 13#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r14 : (regidx.Regidx 14#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r15 : (regidx.Regidx 15#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r17 : (regidx.Regidx 17#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,r1,r5,r6,r7,r10,r11,r13,r14,r15,r17,encdec_creg_backwards] <;> rfl


theorem decode34 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 34 i34 := by
  have h : word p 34 = 0x1d7d313#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode38 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 38 i38 := by
  have h : word p 38 = 0x67c7b3#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode42 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 42 i42 := by
  have h : word p 42 = 0x5853303#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode46 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m 46 i46 := by
  have h : half p 46 = 0x137d#16 := by cases p <;> decide
  rw [Dec16, h]
  have r1 : (regidx.Regidx 1#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r5 : (regidx.Regidx 5#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r6 : (regidx.Regidx 6#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r7 : (regidx.Regidx 7#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r10 : (regidx.Regidx 10#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r11 : (regidx.Regidx 11#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r13 : (regidx.Regidx 13#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r14 : (regidx.Regidx 14#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r15 : (regidx.Regidx 15#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r17 : (regidx.Regidx 17#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,r1,r5,r6,r7,r10,r11,r13,r14,r15,r17,encdec_creg_backwards] <;> rfl


theorem decode48 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m 48 i48 := by
  have h : half p 48 = 0x6934#16 := by cases p <;> decide
  rw [Dec16, h]
  have r1 : (regidx.Regidx 1#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r5 : (regidx.Regidx 5#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r6 : (regidx.Regidx 6#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r7 : (regidx.Regidx 7#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r10 : (regidx.Regidx 10#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r11 : (regidx.Regidx 11#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r13 : (regidx.Regidx 13#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r14 : (regidx.Regidx 14#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r15 : (regidx.Regidx 15#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r17 : (regidx.Regidx 17#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,r1,r5,r6,r7,r10,r11,r13,r14,r15,r17,encdec_creg_backwards] <;> rfl


theorem decode50 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m 50 i50 := by
  have h : half p 50 = 0x96aa#16 := by cases p <;> decide
  rw [Dec16, h]
  have r1 : (regidx.Regidx 1#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r5 : (regidx.Regidx 5#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r6 : (regidx.Regidx 6#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r7 : (regidx.Regidx 7#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r10 : (regidx.Regidx 10#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r11 : (regidx.Regidx 11#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r13 : (regidx.Regidx 13#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r14 : (regidx.Regidx 14#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r15 : (regidx.Regidx 15#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r17 : (regidx.Regidx 17#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,r1,r5,r6,r7,r10,r11,r13,r14,r15,r17,encdec_creg_backwards] <;> rfl


theorem decode52 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m 52 i52 := by
  have h : half p 52 = 0x6518#16 := by cases p <;> decide
  rw [Dec16, h]
  have r1 : (regidx.Regidx 1#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r5 : (regidx.Regidx 5#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r6 : (regidx.Regidx 6#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r7 : (regidx.Regidx 7#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r10 : (regidx.Regidx 10#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r11 : (regidx.Regidx 11#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r13 : (regidx.Regidx 13#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r14 : (regidx.Regidx 14#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r15 : (regidx.Regidx 15#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r17 : (regidx.Regidx 17#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,r1,r5,r6,r7,r10,r11,r13,r14,r15,r17,encdec_creg_backwards] <;> rfl


theorem decode54 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m 54 i54 := by
  have h : half p 54 = 0x953a#16 := by cases p <;> decide
  rw [Dec16, h]
  have r1 : (regidx.Regidx 1#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r5 : (regidx.Regidx 5#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r6 : (regidx.Regidx 6#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r7 : (regidx.Regidx 7#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r10 : (regidx.Regidx 10#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r11 : (regidx.Regidx 11#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r13 : (regidx.Regidx 13#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r14 : (regidx.Regidx 14#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r15 : (regidx.Regidx 15#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r17 : (regidx.Regidx 17#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,r1,r5,r6,r7,r10,r11,r13,r14,r15,r17,encdec_creg_backwards] <;> rfl


theorem decode56 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m 56 i56 := by
  have h : half p 56 = 0x1501#16 := by cases p <;> decide
  rw [Dec16, h]
  have r1 : (regidx.Regidx 1#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r5 : (regidx.Regidx 5#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r6 : (regidx.Regidx 6#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r7 : (regidx.Regidx 7#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r10 : (regidx.Regidx 10#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r11 : (regidx.Regidx 11#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r13 : (regidx.Regidx 13#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r14 : (regidx.Regidx 14#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r15 : (regidx.Regidx 15#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r17 : (regidx.Regidx 17#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,r1,r5,r6,r7,r10,r11,r13,r14,r15,r17,encdec_creg_backwards] <;> rfl


theorem decode58 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 58 i58 := by
  have h : word p 58 = 0x67f7b3#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode62 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 62 i62 := by
  have h : word p 62 = 0x279713#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode66 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m 66 i66 := by
  have h : half p 66 = 0x9736#16 := by cases p <;> decide
  rw [Dec16, h]
  have r1 : (regidx.Regidx 1#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r5 : (regidx.Regidx 5#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r6 : (regidx.Regidx 6#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r7 : (regidx.Regidx 7#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r10 : (regidx.Regidx 10#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r11 : (regidx.Regidx 11#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r13 : (regidx.Regidx 13#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r14 : (regidx.Regidx 14#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r15 : (regidx.Regidx 15#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r17 : (regidx.Regidx 17#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,r1,r5,r6,r7,r10,r11,r13,r14,r15,r17,encdec_creg_backwards] <;> rfl


theorem decode68 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 68 i68 := by
  have h : word p 68 = 0x76283#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode72 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 72 i72 := by
  have h : word p 72 = 0x2028f63#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode76 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 76 i76 := by
  have h : word p 76 = 0x529713#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode80 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m 80 i80 := by
  have h : half p 80 = 0x972a#16 := by cases p <;> decide
  rw [Dec16, h]
  have r1 : (regidx.Regidx 1#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r5 : (regidx.Regidx 5#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r6 : (regidx.Regidx 6#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r7 : (regidx.Regidx 7#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r10 : (regidx.Regidx 10#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r11 : (regidx.Regidx 11#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r13 : (regidx.Regidx 13#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r14 : (regidx.Regidx 14#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r15 : (regidx.Regidx 15#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r17 : (regidx.Regidx 17#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,r1,r5,r6,r7,r10,r11,r13,r14,r15,r17,encdec_creg_backwards] <;> rfl


theorem decode82 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 82 i82 := by
  have h : word p 82 = 0x5b283#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode86 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 86 i86 := by
  have h : word p 86 = 0x73803#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode90 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 90 i90 := by
  have h : word p 90 = 0x3029463#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode94 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 94 i94 := by
  have h : word p 94 = 0x85b283#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode98 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 98 i98 := by
  have h : word p 98 = 0x873803#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode102 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 102 i102 := by
  have h : word p 102 = 0x1029e63#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode106 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 106 i106 := by
  have h : word p 106 = 0x105b283#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode110 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 110 i110 := by
  have h : word p 110 = 0x1073803#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode114 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 114 i114 := by
  have h : word p 114 = 0x1029863#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode118 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 118 i118 := by
  have h : word p 118 = 0x185b283#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode122 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 122 i122 := by
  have h : word p 122 = 0x1873803#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode126 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 126 i126 := by
  have h : word p 126 = 0x1028663#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode130 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m 130 i130 := by
  have h : half p 130 = 0x785#16 := by cases p <;> decide
  rw [Dec16, h]
  have r1 : (regidx.Regidx 1#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r5 : (regidx.Regidx 5#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r6 : (regidx.Regidx 6#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r7 : (regidx.Regidx 7#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r10 : (regidx.Regidx 10#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r11 : (regidx.Regidx 11#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r13 : (regidx.Regidx 13#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r14 : (regidx.Regidx 14#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r15 : (regidx.Regidx 15#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r17 : (regidx.Regidx 17#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,r1,r5,r6,r7,r10,r11,r13,r14,r15,r17,encdec_creg_backwards] <;> rfl


theorem decode132 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m 132 i132 := by
  have h : half p 132 = 0xbf5d#16 := by cases p <;> decide
  rw [Dec16, h]
  have r1 : (regidx.Regidx 1#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r5 : (regidx.Regidx 5#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r6 : (regidx.Regidx 6#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r7 : (regidx.Regidx 7#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r10 : (regidx.Regidx 10#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r11 : (regidx.Regidx 11#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r13 : (regidx.Regidx 13#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r14 : (regidx.Regidx 14#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r15 : (regidx.Regidx 15#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r17 : (regidx.Regidx 17#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,r1,r5,r6,r7,r10,r11,r13,r14,r15,r17,encdec_creg_backwards] <;> rfl


theorem decode134 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m 134 i134 := by
  have h : half p 134 = 0x4681#16 := by cases p <;> decide
  rw [Dec16, h]
  have r1 : (regidx.Regidx 1#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r5 : (regidx.Regidx 5#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r6 : (regidx.Regidx 6#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r7 : (regidx.Regidx 7#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r10 : (regidx.Regidx 10#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r11 : (regidx.Regidx 11#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r13 : (regidx.Regidx 13#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r14 : (regidx.Regidx 14#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r15 : (regidx.Regidx 15#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r17 : (regidx.Regidx 17#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,r1,r5,r6,r7,r10,r11,r13,r14,r15,r17,encdec_creg_backwards] <;> rfl


theorem decode136 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m 136 i136 := by
  have h : half p 136 = 0xa011#16 := by cases p <;> decide
  rw [Dec16, h]
  have r1 : (regidx.Regidx 1#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r5 : (regidx.Regidx 5#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r6 : (regidx.Regidx 6#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r7 : (regidx.Regidx 7#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r10 : (regidx.Regidx 10#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r11 : (regidx.Regidx 11#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r13 : (regidx.Regidx 13#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r14 : (regidx.Regidx 14#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r15 : (regidx.Regidx 15#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r17 : (regidx.Regidx 17#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,r1,r5,r6,r7,r10,r11,r13,r14,r15,r17,encdec_creg_backwards] <;> rfl


theorem decode138 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m 138 i138 := by
  have h : half p 138 = 0x4685#16 := by cases p <;> decide
  rw [Dec16, h]
  have r1 : (regidx.Regidx 1#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r5 : (regidx.Regidx 5#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r6 : (regidx.Regidx 6#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r7 : (regidx.Regidx 7#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r10 : (regidx.Regidx 10#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r11 : (regidx.Regidx 11#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r13 : (regidx.Regidx 13#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r14 : (regidx.Regidx 14#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r15 : (regidx.Regidx 15#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r17 : (regidx.Regidx 17#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,r1,r5,r6,r7,r10,r11,r13,r14,r15,r17,encdec_creg_backwards] <;> rfl


theorem decode140 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m 140 i140 := by
  have h : half p 140 = 0xe214#16 := by cases p <;> decide
  rw [Dec16, h]
  have r1 : (regidx.Regidx 1#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r5 : (regidx.Regidx 5#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r6 : (regidx.Regidx 6#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r7 : (regidx.Regidx 7#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r10 : (regidx.Regidx 10#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r11 : (regidx.Regidx 11#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r13 : (regidx.Regidx 13#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r14 : (regidx.Regidx 14#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r15 : (regidx.Regidx 15#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r17 : (regidx.Regidx 17#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,r1,r5,r6,r7,r10,r11,r13,r14,r15,r17,encdec_creg_backwards] <;> rfl


theorem decode142 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m 142 i142 := by
  have h : half p 142 = 0x4501#16 := by cases p <;> decide
  rw [Dec16, h]
  have r1 : (regidx.Regidx 1#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r5 : (regidx.Regidx 5#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r6 : (regidx.Regidx 6#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r7 : (regidx.Regidx 7#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r10 : (regidx.Regidx 10#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r11 : (regidx.Regidx 11#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r13 : (regidx.Regidx 13#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r14 : (regidx.Regidx 14#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r15 : (regidx.Regidx 15#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r17 : (regidx.Regidx 17#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,r1,r5,r6,r7,r10,r11,r13,r14,r15,r17,encdec_creg_backwards] <;> rfl


theorem decode144 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m 144 i144 := by
  have h : half p 144 = 0x8082#16 := by cases p <;> decide
  rw [Dec16, h]
  have r1 : (regidx.Regidx 1#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r5 : (regidx.Regidx 5#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r6 : (regidx.Regidx 6#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r7 : (regidx.Regidx 7#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r10 : (regidx.Regidx 10#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r11 : (regidx.Regidx 11#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r13 : (regidx.Regidx 13#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r14 : (regidx.Regidx 14#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r15 : (regidx.Regidx 15#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r17 : (regidx.Regidx 17#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,r1,r5,r6,r7,r10,r11,r13,r14,r15,r17,encdec_creg_backwards] <;> rfl

end Lantern.Proofs.RISCV64.SeenFindKey

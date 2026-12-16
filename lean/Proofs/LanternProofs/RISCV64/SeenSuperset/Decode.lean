import LanternProofs.RISCV64.SeenSuperset.Program

noncomputable section
namespace Lantern.Proofs.RISCV64.SeenSuperset

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.SeenSuperset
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
abbrev i10 : instruction := br 6 0 156 .BEQ
abbrev i14 : instruction := readAt 28 5 0
abbrev i18 : instruction := readAt 29 11 0
abbrev i22 : instruction := br 28 29 136 .BNE
abbrev i26 : instruction := readAt 28 5 40
abbrev i30 : instruction := readAt 29 11 8
abbrev i34 : instruction := br 28 29 124 .BNE
abbrev i38 : instruction := readAt 28 5 48
abbrev i42 : instruction := readAt 29 11 16
abbrev i46 : instruction := br 28 29 112 .BNE
abbrev i50 : instruction := readAt 28 5 56
abbrev i54 : instruction := readAt 29 11 24
abbrev i58 : instruction := br 28 29 100 .BNE
abbrev i62 : instruction := readAt 28 5 8
abbrev i66 : instruction := readAt 29 12 0
abbrev i70 : instruction := br 28 29 88 .BNE
abbrev i74 : instruction := readAt 28 5 16
abbrev i78 : instruction := readAt 29 12 8
abbrev i82 : instruction := br 28 29 76 .BNE
abbrev i86 : instruction := readAt 28 5 24
abbrev i90 : instruction := readAt 29 12 16
abbrev i94 : instruction := br 28 29 64 .BNE
abbrev i98 : instruction := readAt 28 5 32
abbrev i102 : instruction := readAt 29 12 24
abbrev i106 : instruction := br 28 29 52 .BNE
abbrev i110 : instruction := readAt 7 11 24
abbrev i114 : instruction := .Make_instruction_C (.C_ADDI (7,.Regidx 7))
abbrev i116 : instruction := shift 7 7 3 .SRLI
abbrev i120 : instruction := .Make_instruction_C (.C_LI (0,.Regidx 28))
abbrev i122 : instruction := br 28 7 52 .BGEU
abbrev i126 : instruction := alu 29 5 28 .ADD
abbrev i130 : instruction := .Make_instruction_L (.LOAD (64,.Regidx 29,.Regidx 29,true,1))
abbrev i134 : instruction := alu 30 13 28 .ADD
abbrev i138 : instruction := .Make_instruction_L (.LOAD (0,.Regidx 30,.Regidx 30,true,1))
abbrev i142 : instruction := .Make_instruction_I (.ITYPE (-1,.Regidx 29,.Regidx 31,.XORI))
abbrev i146 : instruction := alu 31 31 30 .AND
abbrev i150 : instruction := br 31 0 8 .BNE
abbrev i154 : instruction := .Make_instruction_C (.C_ADDI (1,.Regidx 28))
abbrev i156 : instruction := .Make_instruction_C (.C_J (-17))
abbrev i158 : instruction := addi 5 5 320
abbrev i162 : instruction := .Make_instruction_C (.C_ADDI (-1,.Regidx 6))
abbrev i164 : instruction := .Make_instruction_C (.C_J (-77))
abbrev i166 : instruction := publish 0 14 0
abbrev i170 : instruction := .Make_instruction_C (.C_LI (0,.Regidx 10))
abbrev i172 : instruction := .Make_instruction_C (.C_JR (.Regidx 1))
abbrev i174 : instruction := .Make_instruction_C (.C_LI (1,.Regidx 28))
abbrev i176 : instruction := publish 28 14 0
abbrev i180 : instruction := .Make_instruction_C (.C_LI (0,.Regidx 10))
abbrev i182 : instruction := .Make_instruction_C (.C_JR (.Regidx 1))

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
  have h : word p 10 = 0x8030e63#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode14 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 14 i14 := by
  have h : word p 14 = 0x2be03#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode18 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 18 i18 := by
  have h : word p 18 = 0x5be83#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode22 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 22 i22 := by
  have h : word p 22 = 0x9de1463#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode26 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 26 i26 := by
  have h : word p 26 = 0x282be03#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode30 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 30 i30 := by
  have h : word p 30 = 0x85be83#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode34 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 34 i34 := by
  have h : word p 34 = 0x7de1e63#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode38 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 38 i38 := by
  have h : word p 38 = 0x302be03#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode42 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 42 i42 := by
  have h : word p 42 = 0x105be83#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode46 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 46 i46 := by
  have h : word p 46 = 0x7de1863#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode50 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 50 i50 := by
  have h : word p 50 = 0x382be03#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode54 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 54 i54 := by
  have h : word p 54 = 0x185be83#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode58 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 58 i58 := by
  have h : word p 58 = 0x7de1263#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode62 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 62 i62 := by
  have h : word p 62 = 0x82be03#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode66 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 66 i66 := by
  have h : word p 66 = 0x63e83#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode70 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 70 i70 := by
  have h : word p 70 = 0x5de1c63#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode74 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 74 i74 := by
  have h : word p 74 = 0x102be03#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode78 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 78 i78 := by
  have h : word p 78 = 0x863e83#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode82 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 82 i82 := by
  have h : word p 82 = 0x5de1663#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode86 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 86 i86 := by
  have h : word p 86 = 0x182be03#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode90 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 90 i90 := by
  have h : word p 90 = 0x1063e83#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode94 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 94 i94 := by
  have h : word p 94 = 0x5de1063#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode98 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 98 i98 := by
  have h : word p 98 = 0x202be03#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode102 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 102 i102 := by
  have h : word p 102 = 0x1863e83#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode106 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 106 i106 := by
  have h : word p 106 = 0x3de1a63#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode110 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 110 i110 := by
  have h : word p 110 = 0x185b383#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode114 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m 114 i114 := by
  have h : half p 114 = 0x39d#16 := by cases p <;> decide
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


theorem decode116 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 116 i116 := by
  have h : word p 116 = 0x33d393#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode120 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m 120 i120 := by
  have h : half p 120 = 0x4e01#16 := by cases p <;> decide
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


theorem decode122 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 122 i122 := by
  have h : word p 122 = 0x27e7a63#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode126 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 126 i126 := by
  have h : word p 126 = 0x1c28eb3#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode130 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 130 i130 := by
  have h : word p 130 = 0x40ece83#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode134 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 134 i134 := by
  have h : word p 134 = 0x1c68f33#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode138 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 138 i138 := by
  have h : word p 138 = 0xf4f03#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode142 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 142 i142 := by
  have h : word p 142 = 0xfffecf93#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode146 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 146 i146 := by
  have h : word p 146 = 0x1efffb3#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode150 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 150 i150 := by
  have h : word p 150 = 0xf9463#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode154 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m 154 i154 := by
  have h : half p 154 = 0xe05#16 := by cases p <;> decide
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


theorem decode156 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m 156 i156 := by
  have h : half p 156 = 0xbff9#16 := by cases p <;> decide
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


theorem decode158 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 158 i158 := by
  have h : word p 158 = 0x14028293#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode162 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m 162 i162 := by
  have h : half p 162 = 0x137d#16 := by cases p <;> decide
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


theorem decode164 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m 164 i164 := by
  have h : half p 164 = 0xb79d#16 := by cases p <;> decide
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


theorem decode166 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 166 i166 := by
  have h : word p 166 = 0x73023#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode170 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m 170 i170 := by
  have h : half p 170 = 0x4501#16 := by cases p <;> decide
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


theorem decode172 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m 172 i172 := by
  have h : half p 172 = 0x8082#16 := by cases p <;> decide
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


theorem decode174 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m 174 i174 := by
  have h : half p 174 = 0x4e05#16 := by cases p <;> decide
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


theorem decode176 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 176 i176 := by
  have h : word p 176 = 0x1c73023#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode180 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m 180 i180 := by
  have h : half p 180 = 0x4501#16 := by cases p <;> decide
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


theorem decode182 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m 182 i182 := by
  have h : half p 182 = 0x8082#16 := by cases p <;> decide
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

end Lantern.Proofs.RISCV64.SeenSuperset

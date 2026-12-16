import LanternProofs.RISCV64.AppendPendingDeposit.Program

noncomputable section
namespace Lantern.Proofs.RISCV64.AppendPendingDeposit

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.AppendPendingDeposit
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions shift loadRoom br)
open lantern_store_size (alu)



private theorem run_extM_ok (m : SailMachine) (b : ScalarBoard m) :
    (currentlyEnabled .Ext_M).run m = .ok true m := by
  rw [currentlyEnabled.eq_def]
  simp [hartSupports, run_map, run_andM, run_readRegister m b.misa] <;> rfl


abbrev lui (rd : Reg) (v : BitVec 20) : instruction :=
  .Make_instruction_U (.UTYPE (v,.Regidx rd,.LUI))
abbrev cLui : instruction := .Make_instruction_C (.C_LUI (3#6,.Regidx 5))
abbrev cAdd (rd rs : Reg) : instruction := .Make_instruction_C (.C_ADD (.Regidx rd,.Regidx rs))
abbrev cInc (rd : Reg) (v : BitVec 6) : instruction := .Make_instruction_C (.C_ADDI (v,.Regidx rd))
abbrev product : instruction := .Make_instruction_M (.MUL (.Regidx 30, .Regidx 7, .Regidx 29, lantern_store_size.mulOp))
abbrev low (k : Shape) := addi 5 5 (BitVec.ofNat 12 k.offset)

theorem decodeHi (k : Shape) (m : SailMachine) (b : ScalarBoard m) (h : first k = 4) :
    Dec32 k m (0) (lui 5 0x29c) := by
  have eq : codeWord k (0) = 0x29c2b7#32 := by cases k <;> first | decide | contradiction
  rw [Dec32,eq]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards] <;> rfl

theorem decodeShort (k : Shape) (m : SailMachine) (b : ScalarBoard m) (h : first k = 2) :
    Dec16 k m (0) (cLui) := by
  have eq : half k (0) = 0x628d#16 := by cases k <;> first | decide | contradiction
  rw [Dec16,eq]
  have nsp : (regidx.Regidx 5#5 != sp) = true := by simp [sp,bne_regidx]; decide
  have n1 : (regidx.Regidx 1#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have n5 : (regidx.Regidx 5#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have n6 : (regidx.Regidx 6#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have n7 : (regidx.Regidx 7#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have n10 : (regidx.Regidx 10#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have n11 : (regidx.Regidx 11#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have n29 : (regidx.Regidx 29#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have n30 : (regidx.Regidx 30#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,nsp,n1,n5,n6,n7,n10,n11,n29,n30,encdec_creg_backwards] <;> rfl

theorem decodeLow0 (k : Shape) (m : SailMachine) (b : ScalarBoard m) (h : k = .mainnet) :
    Dec32 k m (first k) (low k) := by
  subst k
  change (ext_decode 0x2b828293#32).run m = _
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards] <;> rfl

theorem decodeLow1 (k : Shape) (m : SailMachine) (b : ScalarBoard m) (h : k = .mainnetG) :
    Dec32 k m (first k) (low k) := by
  subst k
  change (ext_decode 0x2c828293#32).run m = _
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards] <;> rfl

theorem decodeLow2 (k : Shape) (m : SailMachine) (b : ScalarBoard m) (h : k = .minimal) :
    Dec32 k m (first k) (low k) := by
  subst k
  change (ext_decode 0x8b828293#32).run m = _
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards] <;> rfl

theorem decodeLow3 (k : Shape) (m : SailMachine) (b : ScalarBoard m) (h : k = .minimalG) :
    Dec32 k m (first k) (low k) := by
  subst k
  change (ext_decode 0x8c828293#32).run m = _
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards] <;> rfl

theorem decodeLow (k : Shape) (m : SailMachine) (b : ScalarBoard m)  :
    Dec32 k m (first k) (low k) := by
  cases k
  · exact decodeLow0 _ m b rfl
  · exact decodeLow1 _ m b rfl
  · exact decodeLow2 _ m b rfl
  · exact decodeLow3 _ m b rfl

theorem decodeF4 (k : Shape) (m : SailMachine) (b : ScalarBoard m)  :
    Dec16 k m (first k+4) (cAdd 5 10) := by
  have eq : half k (first k+4) = 0x92aa#16 := by cases k <;> decide
  rw [Dec16,eq]
  have nsp : (regidx.Regidx 5#5 != sp) = true := by simp [sp,bne_regidx]; decide
  have n1 : (regidx.Regidx 1#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have n5 : (regidx.Regidx 5#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have n6 : (regidx.Regidx 6#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have n7 : (regidx.Regidx 7#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have n10 : (regidx.Regidx 10#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have n11 : (regidx.Regidx 11#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have n29 : (regidx.Regidx 29#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have n30 : (regidx.Regidx 30#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,nsp,n1,n5,n6,n7,n10,n11,n29,n30,encdec_creg_backwards] <;> rfl

theorem decodeF6 (k : Shape) (m : SailMachine) (b : ScalarBoard m)  :
    Dec32 k m (first k+6) (readAt 6 5 0) := by
  have eq : codeWord k (first k+6) = 0x2b303#32 := by cases k <;> decide
  rw [Dec32,eq]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards] <;> rfl

theorem decodeF10 (k : Shape) (m : SailMachine) (b : ScalarBoard m)  :
    Dec32 k m (first k+10) (readAt 7 5 8) := by
  have eq : codeWord k (first k+10) = 0x82b383#32 := by cases k <;> decide
  rw [Dec32,eq]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards] <;> rfl

theorem decodeF14 (k : Shape) (m : SailMachine) (b : ScalarBoard m)  :
    Dec32 k m (first k+14) (readAt 28 5 16) := by
  have eq : codeWord k (first k+14) = 0x102be03#32 := by cases k <;> decide
  rw [Dec32,eq]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards] <;> rfl

theorem decodeF18 (k : Shape) (m : SailMachine) (b : ScalarBoard m) (h : k.capped = true) :
    Dec32 k m (first k+18) (lui 29 0x8000) := by
  have eq : codeWord k (first k+18) = 0x8000eb7#32 := by cases k <;> first | decide | contradiction
  rw [Dec32,eq]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards] <;> rfl

theorem decodeF22 (k : Shape) (m : SailMachine) (b : ScalarBoard m) (h : k.capped = true) :
    Dec32 k m (first k+22) (br 7 29 52 .BGEU) := by
  have eq : codeWord k (first k+22) = 0x3d3fa63#32 := by cases k <;> first | decide | contradiction
  rw [Dec32,eq]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards] <;> rfl

theorem decode0 (k : Shape) (m : SailMachine) (b : ScalarBoard m)  :
    Dec32 k m (cut k) (addi 30 0 192) := by
  have eq : codeWord k (cut k) = 0xc000f13#32 := by cases k <;> decide
  rw [Dec32,eq]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards] <;> rfl

theorem decode4 (k : Shape) (m : SailMachine) (b : ScalarBoard m)  :
    Dec32 k m (cut k+4) (product) := by
  have eq : codeWord k (cut k+4) = 0x3e38eb3#32 := by cases k <;> decide
  rw [Dec32,eq]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards] <;> rfl

theorem decode8 (k : Shape) (m : SailMachine) (b : ScalarBoard m)  :
    Dec16 k m (cut k+8) (cAdd 6 29) := by
  have eq : half k (cut k+8) = 0x9376#16 := by cases k <;> decide
  rw [Dec16,eq]
  have nsp : (regidx.Regidx 5#5 != sp) = true := by simp [sp,bne_regidx]; decide
  have n1 : (regidx.Regidx 1#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have n5 : (regidx.Regidx 5#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have n6 : (regidx.Regidx 6#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have n7 : (regidx.Regidx 7#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have n10 : (regidx.Regidx 10#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have n11 : (regidx.Regidx 11#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have n29 : (regidx.Regidx 29#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have n30 : (regidx.Regidx 30#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,nsp,n1,n5,n6,n7,n10,n11,n29,n30,encdec_creg_backwards] <;> rfl

theorem decode10 (k : Shape) (m : SailMachine) (b : ScalarBoard m)  :
    Dec32 k m (cut k+10) (alu 28 28 6 .SUB) := by
  have eq : codeWord k (cut k+10) = 0x406e0e33#32 := by cases k <;> decide
  rw [Dec32,eq]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards] <;> rfl

theorem decode14 (k : Shape) (m : SailMachine) (b : ScalarBoard m)  :
    Dec32 k m (cut k+14) (br 28 30 34 .BLTU) := by
  have eq : codeWord k (cut k+14) = 0x3ee6163#32 := by cases k <;> decide
  rw [Dec32,eq]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards] <;> rfl

theorem decode18 (k : Shape) (m : SailMachine) (b : ScalarBoard m)  :
    Dec16 k m (cut k+18) (cInc 7 1) := by
  have eq : half k (cut k+18) = 0x385#16 := by cases k <;> decide
  rw [Dec16,eq]
  have nsp : (regidx.Regidx 5#5 != sp) = true := by simp [sp,bne_regidx]; decide
  have n1 : (regidx.Regidx 1#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have n5 : (regidx.Regidx 5#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have n6 : (regidx.Regidx 6#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have n7 : (regidx.Regidx 7#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have n10 : (regidx.Regidx 10#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have n11 : (regidx.Regidx 11#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have n29 : (regidx.Regidx 29#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have n30 : (regidx.Regidx 30#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,nsp,n1,n5,n6,n7,n10,n11,n29,n30,encdec_creg_backwards] <;> rfl

theorem decode20 (k : Shape) (m : SailMachine) (b : ScalarBoard m)  :
    Dec32 k m (cut k+20) (publish 7 5 8) := by
  have eq : codeWord k (cut k+20) = 0x72b423#32 := by cases k <;> decide
  rw [Dec32,eq]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards] <;> rfl

theorem decode24 (k : Shape) (m : SailMachine) (b : ScalarBoard m)  :
    Dec16 k m (cut k+24) (cAdd 6 10) := by
  have eq : half k (cut k+24) = 0x932a#16 := by cases k <;> decide
  rw [Dec16,eq]
  have nsp : (regidx.Regidx 5#5 != sp) = true := by simp [sp,bne_regidx]; decide
  have n1 : (regidx.Regidx 1#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have n5 : (regidx.Regidx 5#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have n6 : (regidx.Regidx 6#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have n7 : (regidx.Regidx 7#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have n10 : (regidx.Regidx 10#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have n11 : (regidx.Regidx 11#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have n29 : (regidx.Regidx 29#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have n30 : (regidx.Regidx 30#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,nsp,n1,n5,n6,n7,n10,n11,n29,n30,encdec_creg_backwards] <;> rfl

theorem decode26 (k : Shape) (m : SailMachine) (b : ScalarBoard m)  :
    Dec32 k m (cut k+26) (readAt 29 11 0) := by
  have eq : codeWord k (cut k+26) = 0x5be83#32 := by cases k <;> decide
  rw [Dec32,eq]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards] <;> rfl

theorem decode30 (k : Shape) (m : SailMachine) (b : ScalarBoard m)  :
    Dec32 k m (cut k+30) (publish 29 6 0) := by
  have eq : codeWord k (cut k+30) = 0x1d33023#32 := by cases k <;> decide
  rw [Dec32,eq]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards] <;> rfl

theorem decode34 (k : Shape) (m : SailMachine) (b : ScalarBoard m)  :
    Dec16 k m (cut k+34) (cInc 11 8) := by
  have eq : half k (cut k+34) = 0x5a1#16 := by cases k <;> decide
  rw [Dec16,eq]
  have nsp : (regidx.Regidx 5#5 != sp) = true := by simp [sp,bne_regidx]; decide
  have n1 : (regidx.Regidx 1#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have n5 : (regidx.Regidx 5#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have n6 : (regidx.Regidx 6#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have n7 : (regidx.Regidx 7#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have n10 : (regidx.Regidx 10#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have n11 : (regidx.Regidx 11#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have n29 : (regidx.Regidx 29#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have n30 : (regidx.Regidx 30#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,nsp,n1,n5,n6,n7,n10,n11,n29,n30,encdec_creg_backwards] <;> rfl

theorem decode36 (k : Shape) (m : SailMachine) (b : ScalarBoard m)  :
    Dec16 k m (cut k+36) (cInc 6 8) := by
  have eq : half k (cut k+36) = 0x321#16 := by cases k <;> decide
  rw [Dec16,eq]
  have nsp : (regidx.Regidx 5#5 != sp) = true := by simp [sp,bne_regidx]; decide
  have n1 : (regidx.Regidx 1#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have n5 : (regidx.Regidx 5#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have n6 : (regidx.Regidx 6#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have n7 : (regidx.Regidx 7#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have n10 : (regidx.Regidx 10#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have n11 : (regidx.Regidx 11#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have n29 : (regidx.Regidx 29#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have n30 : (regidx.Regidx 30#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,nsp,n1,n5,n6,n7,n10,n11,n29,n30,encdec_creg_backwards] <;> rfl

theorem decode38 (k : Shape) (m : SailMachine) (b : ScalarBoard m)  :
    Dec16 k m (cut k+38) (cInc 30 (-8)) := by
  have eq : half k (cut k+38) = 0x1f61#16 := by cases k <;> decide
  rw [Dec16,eq]
  have nsp : (regidx.Regidx 5#5 != sp) = true := by simp [sp,bne_regidx]; decide
  have n1 : (regidx.Regidx 1#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have n5 : (regidx.Regidx 5#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have n6 : (regidx.Regidx 6#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have n7 : (regidx.Regidx 7#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have n10 : (regidx.Regidx 10#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have n11 : (regidx.Regidx 11#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have n29 : (regidx.Regidx 29#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have n30 : (regidx.Regidx 30#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,nsp,n1,n5,n6,n7,n10,n11,n29,n30,encdec_creg_backwards] <;> rfl

theorem decode40 (k : Shape) (m : SailMachine) (b : ScalarBoard m)  :
    Dec32 k m (cut k+40) (br 30 0 (-14) .BNE) := by
  have eq : codeWord k (cut k+40) = 0xfe0f19e3#32 := by cases k <;> decide
  rw [Dec32,eq]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards] <;> rfl

theorem decode44 (k : Shape) (m : SailMachine) (b : ScalarBoard m)  :
    Dec16 k m (cut k+44) (cStatus 0) := by
  have eq : half k (cut k+44) = 0x4501#16 := by cases k <;> decide
  rw [Dec16,eq]
  have nsp : (regidx.Regidx 5#5 != sp) = true := by simp [sp,bne_regidx]; decide
  have n1 : (regidx.Regidx 1#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have n5 : (regidx.Regidx 5#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have n6 : (regidx.Regidx 6#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have n7 : (regidx.Regidx 7#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have n10 : (regidx.Regidx 10#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have n11 : (regidx.Regidx 11#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have n29 : (regidx.Regidx 29#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have n30 : (regidx.Regidx 30#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,nsp,n1,n5,n6,n7,n10,n11,n29,n30,encdec_creg_backwards] <;> rfl

theorem decode46 (k : Shape) (m : SailMachine) (b : ScalarBoard m)  :
    Dec16 k m (cut k+46) (returnInst) := by
  have eq : half k (cut k+46) = 0x8082#16 := by cases k <;> decide
  rw [Dec16,eq]
  have nsp : (regidx.Regidx 5#5 != sp) = true := by simp [sp,bne_regidx]; decide
  have n1 : (regidx.Regidx 1#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have n5 : (regidx.Regidx 5#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have n6 : (regidx.Regidx 6#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have n7 : (regidx.Regidx 7#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have n10 : (regidx.Regidx 10#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have n11 : (regidx.Regidx 11#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have n29 : (regidx.Regidx 29#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have n30 : (regidx.Regidx 30#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,nsp,n1,n5,n6,n7,n10,n11,n29,n30,encdec_creg_backwards] <;> rfl

theorem decode48 (k : Shape) (m : SailMachine) (b : ScalarBoard m)  :
    Dec16 k m (cut k+48) (cStatus 1) := by
  have eq : half k (cut k+48) = 0x4505#16 := by cases k <;> decide
  rw [Dec16,eq]
  have nsp : (regidx.Regidx 5#5 != sp) = true := by simp [sp,bne_regidx]; decide
  have n1 : (regidx.Regidx 1#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have n5 : (regidx.Regidx 5#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have n6 : (regidx.Regidx 6#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have n7 : (regidx.Regidx 7#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have n10 : (regidx.Regidx 10#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have n11 : (regidx.Regidx 11#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have n29 : (regidx.Regidx 29#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have n30 : (regidx.Regidx 30#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,nsp,n1,n5,n6,n7,n10,n11,n29,n30,encdec_creg_backwards] <;> rfl

theorem decode50 (k : Shape) (m : SailMachine) (b : ScalarBoard m)  :
    Dec16 k m (cut k+50) (returnInst) := by
  have eq : half k (cut k+50) = 0x8082#16 := by cases k <;> decide
  rw [Dec16,eq]
  have nsp : (regidx.Regidx 5#5 != sp) = true := by simp [sp,bne_regidx]; decide
  have n1 : (regidx.Regidx 1#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have n5 : (regidx.Regidx 5#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have n6 : (regidx.Regidx 6#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have n7 : (regidx.Regidx 7#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have n10 : (regidx.Regidx 10#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have n11 : (regidx.Regidx 11#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have n29 : (regidx.Regidx 29#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have n30 : (regidx.Regidx 30#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,nsp,n1,n5,n6,n7,n10,n11,n29,n30,encdec_creg_backwards] <;> rfl


end Lantern.Proofs.RISCV64.AppendPendingDeposit

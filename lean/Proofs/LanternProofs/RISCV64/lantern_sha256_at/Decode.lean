import LanternProofs.RISCV64.lantern_sha256_at.Linked

/-! Decodes of the fixed Gloas SHA-at words for the scalar Sail board. -/
namespace Lantern.Proofs.RISCV64.lantern_sha256_at.Decode

open LeanRV64D LeanRV64D.Functions
open Sail.ConcurrencyInterfaceV1 Lantern.Proofs.RISCV64.Helpers
open Lantern.Models.RISCV64
open Lantern.Proofs.RISCV64.SailData

abbrev i00 : instruction := .Make_instruction_C (.C_ADDI (0x30#6, .Regidx 2#5))
abbrev i02 : instruction := .Make_instruction_C (.C_SDSP (0#6, .Regidx 1#5))
abbrev i04 : instruction := .Make_instruction_C (.C_MV (.Regidx 14#5, .Regidx 10#5))
abbrev i06 : instruction := .Make_instruction_C (.C_MV (.Regidx 10#5, .Regidx 12#5))
abbrev i08 : instruction := .Make_instruction_C (.C_LD (0#5, .Cregidx 3#3, .Cregidx 4#3))
abbrev i0a : instruction := .Make_instruction_C (.C_MV (.Regidx 11#5, .Regidx 14#5))
abbrev i0c : instruction := .Make_instruction_S (.SHIFTIOP (61#6, .Regidx 12#5, .Regidx 14#5, .SRLI))
abbrev i10 : instruction := .Make_instruction_C (.C_BNEZ (16#8, .Cregidx 6#3))
abbrev i12 : instruction := .Make_instruction_R (.RTYPE (.Regidx 10#5, .Regidx 11#5, .Regidx 14#5, .SUB))
abbrev i16 : instruction := .Make_instruction_R (.RTYPE (.Regidx 12#5, .Regidx 14#5, .Regidx 15#5, .ADD))
abbrev i1a : instruction := .Make_instruction_B (.BTYPE (22#13, .Regidx 14#5, .Regidx 15#5, .BLTU))
abbrev i1e : instruction := .Make_instruction_C (.C_SD (0#5, .Cregidx 2#3, .Cregidx 7#3))
abbrev i20 : instruction := .Make_instruction_C (.C_SD (1#5, .Cregidx 2#3, .Cregidx 6#3))
abbrev i22 : instruction := .Make_instruction_C (.C_SD (2#5, .Cregidx 2#3, .Cregidx 4#3))
abbrev i24 : instruction := .Make_instruction_C (.C_MV (.Regidx 11#5, .Regidx 13#5))
abbrev i2e : instruction := .Make_instruction_C (.C_J 2#11)
abbrev i30 : instruction := .Make_instruction_C (.C_LI (4#6, .Regidx 10#5))
abbrev i32 : instruction := .Make_instruction_C (.C_LDSP (0#6, .Regidx 1#5))
abbrev i34 : instruction := .Make_instruction_C (.C_ADDI (0x10#6, .Regidx 2#5))
abbrev i36 : instruction := .Make_instruction_C (.C_JR (.Regidx 1#5))

abbrev i26 (t : Nat) : instruction := .Make_instruction_U (.UTYPE (Linked.callHi t, .Regidx 1#5, .AUIPC))
abbrev i2a (t : Nat) : instruction := .Make_instruction_J (.JALR (Linked.callLo t, .Regidx 1#5, .Regidx 1#5))

private theorem reg_dec (w : BitVec 5) (s : SailMachine) :
    (encdec_reg_backwards w).run s = .ok (.Regidx (Sail.BitVec.extractLsb w 4 0)) s := rfl

private theorem decode_zero_reg : zreg = .Regidx 0#5 := rfl
private theorem decode_reg_beq (r q : BitVec 5) : ((.Regidx r : regidx) == .Regidx q) = (r == q) := rfl
private theorem decode_reg_bne (r q : BitVec 5) : ((.Regidx r : regidx) != .Regidx q) = (r != q) := rfl

private theorem run_currentlyEnabled_zca (s : SailMachine)
    (hm : s.regs.get? .misa = some 0x800000000014112d) :
    (currentlyEnabled .Ext_Zca).run s = .ok true s := by
  have hc : (currentlyEnabled .Ext_C).run s = .ok true s := by
    rw [currentlyEnabled.eq_def]
    simp [hartSupports, run_map, run_andM, Functions.xlen, Functions.not, run_readRegister s hm]
    rfl
  rw [currentlyEnabled.eq_def]
  simp [hc, hartSupports, run_andM, run_map]

private theorem run_currentlyEnabled_pause (s : SailMachine) :
    (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
  simp [currentlyEnabled, hartSupports]

private theorem run_currentlyEnabled_zicfilp (s : SailMachine)
    (hp : s.regs.get? .cur_privilege = some .Machine) (hs : s.regs.get? .mseccfg = some 0) :
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s := by
  have hcsr : (currentlyEnabled .Ext_Zicsr).run s = .ok true s := by
    rw [currentlyEnabled.eq_def]; simp [hartSupports]
  have hlpe : (get_xLPE .Machine).run s = .ok false s := by
    rw [get_xLPE.eq_def]
    simp only [run_bind, run_readRegister s hs, run_pure]
    rfl
  rw [currentlyEnabled.eq_def]
  simp [hcsr, hlpe, run_readRegister s hp, hartSupports, run_andM]

set_option maxRecDepth 16384 in
set_option linter.unusedSimpArgs false in
theorem decode_00 (s : SailMachine) (board : ScalarBoard s) :
    (ext_decode_compressed 0x1141#16).run s = .ok i00 s := by
  change (encdec_compressed_backwards _).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, reg_dec, decode_zero_reg, decode_reg_bne,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_creg_backwards,
    run_currentlyEnabled_zca s board.misa]

set_option maxRecDepth 16384 in
set_option linter.unusedSimpArgs false in
theorem decode_02 (s : SailMachine) (board : ScalarBoard s) :
    (ext_decode_compressed 0xe006#16).run s = .ok i02 s := by
  change (encdec_compressed_backwards _).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, reg_dec, decode_zero_reg, decode_reg_bne,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_creg_backwards,
    run_currentlyEnabled_zca s board.misa]

set_option maxRecDepth 16384 in
set_option linter.unusedSimpArgs false in
theorem decode_04 (s : SailMachine) (board : ScalarBoard s) :
    (ext_decode_compressed 0x872a#16).run s = .ok i04 s := by
  change (encdec_compressed_backwards _).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, reg_dec, decode_zero_reg, decode_reg_bne,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_creg_backwards,
    run_currentlyEnabled_zca s board.misa]

set_option maxRecDepth 16384 in
set_option linter.unusedSimpArgs false in
theorem decode_06 (s : SailMachine) (board : ScalarBoard s) :
    (ext_decode_compressed 0x8532#16).run s = .ok i06 s := by
  change (encdec_compressed_backwards _).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, reg_dec, decode_zero_reg, decode_reg_bne,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_creg_backwards,
    run_currentlyEnabled_zca s board.misa]

set_option maxRecDepth 16384 in
set_option linter.unusedSimpArgs false in
theorem decode_08 (s : SailMachine) (board : ScalarBoard s) :
    (ext_decode_compressed 0x6190#16).run s = .ok i08 s := by
  change (encdec_compressed_backwards _).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, reg_dec, decode_zero_reg, decode_reg_bne,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_creg_backwards,
    run_currentlyEnabled_zca s board.misa]

set_option maxRecDepth 16384 in
set_option linter.unusedSimpArgs false in
theorem decode_0a (s : SailMachine) (board : ScalarBoard s) :
    (ext_decode_compressed 0x85ba#16).run s = .ok i0a s := by
  change (encdec_compressed_backwards _).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, reg_dec, decode_zero_reg, decode_reg_bne,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_creg_backwards,
    run_currentlyEnabled_zca s board.misa]

set_option maxRecDepth 16384 in
set_option linter.unusedSimpArgs false in
theorem decode_0c (s : SailMachine) (board : ScalarBoard s) :
    (ext_decode 0x03d65713#32).run s = .ok i0c s := by
  change (encdec_backwards _).run s = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM_pure, run_orM_pure, run_andM, run_orM,
    reg_dec, decode_zero_reg, decode_reg_beq, decode_reg_bne, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards, encdec_iop_backwards,
    encdec_sop_backwards, run_currentlyEnabled_pause s,
    run_currentlyEnabled_zicfilp s board.privilege board.security]

set_option maxRecDepth 16384 in
set_option linter.unusedSimpArgs false in
theorem decode_10 (s : SailMachine) (board : ScalarBoard s) :
    (ext_decode_compressed 0xe305#16).run s = .ok i10 s := by
  change (encdec_compressed_backwards _).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, reg_dec, decode_zero_reg, decode_reg_bne,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_creg_backwards,
    run_currentlyEnabled_zca s board.misa]

set_option maxRecDepth 16384 in
set_option linter.unusedSimpArgs false in
theorem decode_12 (s : SailMachine) (board : ScalarBoard s) :
    (ext_decode 0x40a58733#32).run s = .ok i12 s := by
  change (encdec_backwards _).run s = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM_pure, run_orM_pure, run_andM, run_orM,
    reg_dec, decode_zero_reg, decode_reg_beq, decode_reg_bne, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards, encdec_iop_backwards,
    encdec_sop_backwards, run_currentlyEnabled_pause s,
    run_currentlyEnabled_zicfilp s board.privilege board.security]

set_option maxRecDepth 16384 in
set_option linter.unusedSimpArgs false in
theorem decode_16 (s : SailMachine) (board : ScalarBoard s) :
    (ext_decode 0x00c707b3#32).run s = .ok i16 s := by
  change (encdec_backwards _).run s = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM_pure, run_orM_pure, run_andM, run_orM,
    reg_dec, decode_zero_reg, decode_reg_beq, decode_reg_bne, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards, encdec_iop_backwards,
    encdec_sop_backwards, run_currentlyEnabled_pause s,
    run_currentlyEnabled_zicfilp s board.privilege board.security]

set_option maxRecDepth 16384 in
set_option linter.unusedSimpArgs false in
theorem decode_1a (s : SailMachine) (board : ScalarBoard s) :
    (ext_decode 0x00e7eb63#32).run s = .ok i1a s := by
  change (encdec_backwards _).run s = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM_pure, run_orM_pure, run_andM, run_orM,
    reg_dec, decode_zero_reg, decode_reg_beq, decode_reg_bne, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards, encdec_iop_backwards,
    encdec_sop_backwards, run_currentlyEnabled_pause s,
    run_currentlyEnabled_zicfilp s board.privilege board.security]

set_option maxRecDepth 16384 in
set_option linter.unusedSimpArgs false in
theorem decode_1e (s : SailMachine) (board : ScalarBoard s) :
    (ext_decode_compressed 0xe11c#16).run s = .ok i1e s := by
  change (encdec_compressed_backwards _).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, reg_dec, decode_zero_reg, decode_reg_bne,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_creg_backwards,
    run_currentlyEnabled_zca s board.misa]

set_option maxRecDepth 16384 in
set_option linter.unusedSimpArgs false in
theorem decode_20 (s : SailMachine) (board : ScalarBoard s) :
    (ext_decode_compressed 0xe518#16).run s = .ok i20 s := by
  change (encdec_compressed_backwards _).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, reg_dec, decode_zero_reg, decode_reg_bne,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_creg_backwards,
    run_currentlyEnabled_zca s board.misa]

set_option maxRecDepth 16384 in
set_option linter.unusedSimpArgs false in
theorem decode_22 (s : SailMachine) (board : ScalarBoard s) :
    (ext_decode_compressed 0xe910#16).run s = .ok i22 s := by
  change (encdec_compressed_backwards _).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, reg_dec, decode_zero_reg, decode_reg_bne,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_creg_backwards,
    run_currentlyEnabled_zca s board.misa]

set_option maxRecDepth 16384 in
set_option linter.unusedSimpArgs false in
theorem decode_24 (s : SailMachine) (board : ScalarBoard s) :
    (ext_decode_compressed 0x85b6#16).run s = .ok i24 s := by
  change (encdec_compressed_backwards _).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, reg_dec, decode_zero_reg, decode_reg_bne,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_creg_backwards,
    run_currentlyEnabled_zca s board.misa]

set_option maxRecDepth 16384 in
set_option linter.unusedSimpArgs false in
theorem decode_2e (s : SailMachine) (board : ScalarBoard s) :
    (ext_decode_compressed 0xa011#16).run s = .ok i2e s := by
  change (encdec_compressed_backwards _).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, reg_dec, decode_zero_reg, decode_reg_bne,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_creg_backwards,
    run_currentlyEnabled_zca s board.misa]

set_option maxRecDepth 16384 in
set_option linter.unusedSimpArgs false in
theorem decode_30 (s : SailMachine) (board : ScalarBoard s) :
    (ext_decode_compressed 0x4511#16).run s = .ok i30 s := by
  change (encdec_compressed_backwards _).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, reg_dec, decode_zero_reg, decode_reg_bne,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_creg_backwards,
    run_currentlyEnabled_zca s board.misa]

set_option maxRecDepth 16384 in
set_option linter.unusedSimpArgs false in
theorem decode_32 (s : SailMachine) (board : ScalarBoard s) :
    (ext_decode_compressed 0x6082#16).run s = .ok i32 s := by
  change (encdec_compressed_backwards _).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, reg_dec, decode_zero_reg, decode_reg_bne,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_creg_backwards,
    run_currentlyEnabled_zca s board.misa]

set_option maxRecDepth 16384 in
set_option linter.unusedSimpArgs false in
theorem decode_34 (s : SailMachine) (board : ScalarBoard s) :
    (ext_decode_compressed 0x0141#16).run s = .ok i34 s := by
  change (encdec_compressed_backwards _).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, reg_dec, decode_zero_reg, decode_reg_bne,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_creg_backwards,
    run_currentlyEnabled_zca s board.misa]

set_option maxRecDepth 16384 in
set_option linter.unusedSimpArgs false in
theorem decode_36 (s : SailMachine) (board : ScalarBoard s) :
    (ext_decode_compressed 0x8082#16).run s = .ok i36 s := by
  change (encdec_compressed_backwards _).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, reg_dec, decode_zero_reg, decode_reg_bne,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_creg_backwards,
    run_currentlyEnabled_zca s board.misa]

end Lantern.Proofs.RISCV64.lantern_sha256_at.Decode

import LanternModels.RISCV64
import LanternModels.RISCV64.lantern_compute_min_epochs_for_block_requestsImage
import LanternProofs.RISCV64.Contract
import LanternProofs.RISCV64.Helpers
import LanternProofs.RISCV64.SailDataHelpers
import LanternReference.ComputeMinEpochsForBlockRequests

/-!
Formal verification of `lantern_compute_min_epochs_for_block_requests` on RISC-V
(`RV64GC`, LP64D) against `Lantern.Reference.ComputeMinEpochsForBlockRequests.spec`,
executing on the pinned Sail model (`Lantern.Models.RISCV64.stepScalar`) over
`bytes0` (phase0..fulu, 22 bytes, 1 `R_RISCV_BRANCH` relocation) and `bytes1`
(gloas, 82 bytes, 6 `R_RISCV_BRANCH` relocations).
-/
noncomputable section

namespace Lantern.RISCV64.lantern_compute_min_epochs_for_block_requests

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models
open Lantern.Models.RISCV64
open Lantern.Models.RISCV64.lantern_compute_min_epochs_for_block_requests
open Lantern.Reference
open Lantern.Reference.ComputeMinEpochsForBlockRequests
open Lantern.Contract
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

abbrev spec := Lantern.Reference.ComputeMinEpochsForBlockRequests.spec

def argsList (a : Args) : List Nat := [a.config, a.out]

def stepBound (_ : Lantern.Reference.Memory) (a : Args) : Nat :=
  if a.fork = .gloas then 22 else 8

private theorem bytes0_size : bytes0.size = 22 := by decide
private theorem bytes1_size : bytes1.size = 82 := by decide

def forkTextBytes (isGloas : Bool) : Nat := if isGloas then 82 else 22

/-- Resolved image bytes with `R_RISCV_BRANCH` relocations applied. -/
def linkedByte (isGloas : Bool) (i : Nat) : BitVec 8 :=
  let raw : UInt8 :=
    if isGloas then (if h : i < bytes1.size then bytes1[i] else 0)
    else (if h : i < bytes0.size then bytes0[i] else 0)
  let patched : UInt8 :=
    if isGloas then
      if relocations1 =
          [⟨0xe, ".local+0x4e", "R_RISCV_BRANCH"⟩,
           ⟨0x1a, ".local+0x4e", "R_RISCV_BRANCH"⟩,
           ⟨0x26, ".local+0x4e", "R_RISCV_BRANCH"⟩,
           ⟨0x2e, ".local+0x4e", "R_RISCV_BRANCH"⟩,
           ⟨0x32, ".local+0x4e", "R_RISCV_BRANCH"⟩,
           ⟨0x44, ".local+0x4e", "R_RISCV_BRANCH"⟩] then
        if i = 0x11 then 0x04
        else if i = 0x1b then 0x9a
        else if i = 0x1d then 0x02
        else if i = 0x27 then 0x64
        else if i = 0x29 then 0x02
        else if i = 0x31 then 0x02
        else if i = 0x33 then 0x8e
        else if i = 0x45 then 0xe5
        else raw
      else raw
    else
      if relocations0 = [⟨0x8, ".local+0x12", "R_RISCV_BRANCH"⟩] then
        if i = 0x9 then 0xe5 else raw
      else raw
  BitVec.ofNat 8 patched.toNat

private def lHalf (isGloas : Bool) (off : Nat) : BitVec 16 :=
  (linkedByte isGloas (off + 1)).append (linkedByte isGloas off)

private def lWord (isGloas : Bool) (off : Nat) : BitVec 32 :=
  (((linkedByte isGloas (off + 3)).append (linkedByte isGloas (off + 2))).append
    (linkedByte isGloas (off + 1))).append (linkedByte isGloas off)

private theorem lh0_00 : lHalf false 0x00 = 0x6150#16     := by decide
private theorem lh0_02 : lHalf false 0x02 = 0x7154#16     := by decide
private theorem lh0_04 : lHalf false 0x04 = 0x8285#16     := by decide
private theorem lh0_06 : lHalf false 0x06 = 0x96b2#16     := by decide
private theorem lw0_08 : lWord false 0x08 = 0x00c6e563#32 := by decide
private theorem lh0_0c : lHalf false 0x0c = 0xe194#16     := by decide
private theorem lh0_0e : lHalf false 0x0e = 0x4501#16     := by decide
private theorem lh0_10 : lHalf false 0x10 = 0x8082#16     := by decide
private theorem lh0_12 : lHalf false 0x12 = 0x4511#16     := by decide
private theorem lh0_14 : lHalf false 0x14 = 0x8082#16     := by decide

private theorem lw1_00 : lWord true  0x00 = 0x55853683#32 := by decide
private theorem lw1_04 : lWord true  0x04 = 0x56053703#32 := by decide
private theorem lh1_08 : lHalf true  0x08 = 0x478d#16     := by decide
private theorem lw1_0a : lWord true  0x0a = 0x02f6b2b3#32 := by decide
private theorem lw1_0e : lWord true  0x0e = 0x04029063#32 := by decide
private theorem lw1_12 : lWord true  0x12 = 0x02f686b3#32 := by decide
private theorem lw1_16 : lWord true  0x16 = 0x02e6b2b3#32 := by decide
private theorem lw1_1a : lWord true  0x1a = 0x02029a63#32 := by decide
private theorem lw1_1e : lWord true  0x1e = 0x02e682b3#32 := by decide
private theorem lw1_22 : lWord true  0x22 = 0x00e70333#32 := by decide
private theorem lw1_26 : lWord true  0x26 = 0x02e36463#32 := by decide
private theorem lw1_2a : lWord true  0x2a = 0x00d303b3#32 := by decide
private theorem lw1_2e : lWord true  0x2e = 0x0263e063#32 := by decide
private theorem lw1_32 : lWord true  0x32 = 0x00038e63#32 := by decide
private theorem lw1_36 : lWord true  0x36 = 0x0272d2b3#32 := by decide
private theorem lw1_3a : lWord true  0x3a = 0x0012d293#32 := by decide
private theorem lh1_3e : lHalf true  0x3e = 0x6150#16     := by decide
private theorem lw1_40 : lWord true  0x40 = 0x005606b3#32 := by decide
private theorem lw1_44 : lWord true  0x44 = 0x00c6e563#32 := by decide
private theorem lh1_48 : lHalf true  0x48 = 0xe194#16     := by decide
private theorem lh1_4a : lHalf true  0x4a = 0x4501#16     := by decide
private theorem lh1_4c : lHalf true  0x4c = 0x8082#16     := by decide
private theorem lh1_4e : lHalf true  0x4e = 0x4511#16     := by decide
private theorem lh1_50 : lHalf true  0x50 = 0x8082#16     := by decide

private abbrev i_cld_delay  : instruction := .Make_instruction_C (.C_LD (16#5, .Cregidx 2#3, .Cregidx 4#3))
private abbrev i_cld_churn  : instruction := .Make_instruction_C (.C_LD (20#5, .Cregidx 2#3, .Cregidx 5#3))
private abbrev i_csrli      : instruction := .Make_instruction_C (.C_SRLI (1#6, .Cregidx 5#3))
private abbrev i_cadd       : instruction := .Make_instruction_C (.C_ADD (.Regidx 13#5, .Regidx 12#5))
private abbrev i_bltu_a3_a2 : instruction := .Make_instruction_B (.BTYPE (10#13, .Regidx 12#5, .Regidx 13#5, .BLTU))
private abbrev i_csd        : instruction := .Make_instruction_C (.C_SD (0#5, .Cregidx 3#3, .Cregidx 5#3))
private abbrev i_li0        : instruction := .Make_instruction_C (.C_LI (0#6, .Regidx 10#5))
private abbrev i_li4        : instruction := .Make_instruction_C (.C_LI (4#6, .Regidx 10#5))
private abbrev i_jr         : instruction := .Make_instruction_C (.C_JR (.Regidx 1#5))

private abbrev i_ld_eg      : instruction := .Make_instruction_L (.LOAD (1368#12, .Regidx 10#5, .Regidx 13#5, false, 8))
private abbrev i_ld_con     : instruction := .Make_instruction_L (.LOAD (1376#12, .Regidx 10#5, .Regidx 14#5, false, 8))
private abbrev i_cli3       : instruction := .Make_instruction_C (.C_LI (3#6, .Regidx 15#5))
private abbrev i_mulhu_3e   : instruction :=
  .Make_instruction_M (.MUL (.Regidx 15#5, .Regidx 13#5, .Regidx 5#5,
    { result_part := .High, signed_rs1 := .Unsigned, signed_rs2 := .Unsigned }))
private abbrev i_bne1       : instruction := .Make_instruction_B (.BTYPE (64#13, .Regidx 0#5, .Regidx 5#5, .BNE))
private abbrev i_mul_3e     : instruction :=
  .Make_instruction_M (.MUL (.Regidx 15#5, .Regidx 13#5, .Regidx 13#5,
    { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed }))
private abbrev i_mulhu_3ec  : instruction :=
  .Make_instruction_M (.MUL (.Regidx 14#5, .Regidx 13#5, .Regidx 5#5,
    { result_part := .High, signed_rs1 := .Unsigned, signed_rs2 := .Unsigned }))
private abbrev i_bne2       : instruction := .Make_instruction_B (.BTYPE (52#13, .Regidx 0#5, .Regidx 5#5, .BNE))
private abbrev i_mul_3ec    : instruction :=
  .Make_instruction_M (.MUL (.Regidx 14#5, .Regidx 13#5, .Regidx 5#5,
    { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed }))
private abbrev i_add_2c     : instruction := .Make_instruction_R (.RTYPE (.Regidx 14#5, .Regidx 14#5, .Regidx 6#5, .ADD))
private abbrev i_bltu_2c    : instruction := .Make_instruction_B (.BTYPE (40#13, .Regidx 14#5, .Regidx 6#5, .BLTU))
private abbrev i_add_den    : instruction := .Make_instruction_R (.RTYPE (.Regidx 13#5, .Regidx 6#5, .Regidx 7#5, .ADD))
private abbrev i_bltu_den   : instruction := .Make_instruction_B (.BTYPE (32#13, .Regidx 6#5, .Regidx 7#5, .BLTU))
private abbrev i_beq_den    : instruction := .Make_instruction_B (.BTYPE (28#13, .Regidx 0#5, .Regidx 7#5, .BEQ))
private abbrev i_divu       : instruction := .Make_instruction_D (.DIV (.Regidx 7#5, .Regidx 5#5, .Regidx 5#5, true))
private abbrev i_srli1      : instruction := .Make_instruction_S (.SHIFTIOP (1#6, .Regidx 5#5, .Regidx 5#5, .SRLI))
private abbrev i_add_res    : instruction := .Make_instruction_R (.RTYPE (.Regidx 5#5, .Regidx 12#5, .Regidx 13#5, .ADD))

/-! ### Exact Instruction Decodes -/

private theorem run_extM_ok (m : SailMachine) (b : ScalarBoard m) :
    (currentlyEnabled .Ext_M).run m = .ok true m := by
  rw [currentlyEnabled.eq_def]
  simp [hartSupports, run_map, run_andM, run_readRegister m b.misa] <;> rfl

private theorem dec_cld_delay (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x6150#16).run m = .ok i_cld_delay m := by
  unfold ext_decode_compressed encdec_compressed_backwards i_cld_delay
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec_cld_churn (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x7154#16).run m = .ok i_cld_churn m := by
  unfold ext_decode_compressed encdec_compressed_backwards i_cld_churn
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec_csrli (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x8285#16).run m = .ok i_csrli m := by
  unfold ext_decode_compressed encdec_compressed_backwards i_csrli
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec_cadd (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x96b2#16).run m = .ok i_cadd m := by
  unfold ext_decode_compressed encdec_compressed_backwards i_cadd
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg,
    Functions.xlen, zero_extend, Sail.BitVec.zeroExtend,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_bltu_a3_a2 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00c6e563#32).run m = .ok i_bltu_a3_a2 m := by
  unfold ext_decode encdec_backwards i_bltu_a3_a2
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_csd (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xe194#16).run m = .ok i_csd m := by
  unfold ext_decode_compressed encdec_compressed_backwards i_csd
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec_li0 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x4501#16).run m = .ok i_li0 m := by
  unfold ext_decode_compressed encdec_compressed_backwards i_li0
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec_li4 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x4511#16).run m = .ok i_li4 m := by
  unfold ext_decode_compressed encdec_compressed_backwards i_li4
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec_jr (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x8082#16).run m = .ok i_jr m := by
  unfold ext_decode_compressed encdec_compressed_backwards i_jr
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg, zero_extend,
    Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb,
    run_zca_ok m b.bare]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_ld_eg (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x55853683#32).run m = .ok i_ld_eg m := by
  unfold ext_decode encdec_backwards i_ld_eg
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_ld_con (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x56053703#32).run m = .ok i_ld_con m := by
  unfold ext_decode encdec_backwards i_ld_con
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_cli3 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x478d#16).run m = .ok i_cli3 m := by
  unfold ext_decode_compressed encdec_compressed_backwards i_cli3
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_mulhu_3e (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x02f6b2b3#32).run m = .ok i_mulhu_3e m := by
  have hslice : BitVec.extractLsb' 12 (14 - 12 + 1) 0x02f6b2b3#32 = 0b011#3 := by decide
  unfold ext_decode encdec_backwards i_mulhu_3e
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, run_orM, run_extM_ok m b, encdec_mul_op_backwards,
    Sail.BitVec.extractLsb, BitVec.extractLsb, hslice, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_bne1 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x04029063#32).run m = .ok i_bne1 m := by
  unfold ext_decode encdec_backwards i_bne1
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_mul_3e (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x02f686b3#32).run m = .ok i_mul_3e m := by
  have hslice : BitVec.extractLsb' 12 (14 - 12 + 1) 0x02f686b3#32 = 0b000#3 := by decide
  unfold ext_decode encdec_backwards i_mul_3e
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, run_orM, run_extM_ok m b, encdec_mul_op_backwards,
    Sail.BitVec.extractLsb, BitVec.extractLsb, hslice, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_mulhu_3ec (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x02e6b2b3#32).run m = .ok i_mulhu_3ec m := by
  have hslice : BitVec.extractLsb' 12 (14 - 12 + 1) 0x02e6b2b3#32 = 0b011#3 := by decide
  unfold ext_decode encdec_backwards i_mulhu_3ec
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, run_orM, run_extM_ok m b, encdec_mul_op_backwards,
    Sail.BitVec.extractLsb, BitVec.extractLsb, hslice, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_bne2 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x02029a63#32).run m = .ok i_bne2 m := by
  unfold ext_decode encdec_backwards i_bne2
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_mul_3ec (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x02e682b3#32).run m = .ok i_mul_3ec m := by
  have hslice : BitVec.extractLsb' 12 (14 - 12 + 1) 0x02e682b3#32 = 0b000#3 := by decide
  unfold ext_decode encdec_backwards i_mul_3ec
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, run_orM, run_extM_ok m b, encdec_mul_op_backwards,
    Sail.BitVec.extractLsb, BitVec.extractLsb, hslice, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_add_2c (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00e70333#32).run m = .ok i_add_2c m := by
  unfold ext_decode encdec_backwards i_add_2c
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_bltu_2c (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x02e36463#32).run m = .ok i_bltu_2c m := by
  unfold ext_decode encdec_backwards i_bltu_2c
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_add_den (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00d303b3#32).run m = .ok i_add_den m := by
  unfold ext_decode encdec_backwards i_add_den
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_bltu_den (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0263e063#32).run m = .ok i_bltu_den m := by
  unfold ext_decode encdec_backwards i_bltu_den
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_beq_den (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00038e63#32).run m = .ok i_beq_den m := by
  unfold ext_decode encdec_backwards i_beq_den
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_divu (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0272d2b3#32).run m = .ok i_divu m := by
  unfold ext_decode encdec_backwards i_divu
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, run_extM_ok m b,
    Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_srli1 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0012d293#32).run m = .ok i_srli1 m := by
  unfold ext_decode encdec_backwards i_srli1
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_add_res (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x005606b3#32).run m = .ok i_add_res m := by
  unfold ext_decode encdec_backwards i_add_res
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

/-! ### Symbolic CPU Semantics & Walk -/

def instRet (ins : instruction) : Bool :=
  isRetIns ins

def dataAccessesAt (s : CPU) (i : instruction) : List DataAccess :=
  match i with
  | .Make_instruction_C (.C_LD (16#5, .Cregidx 2#3, .Cregidx 4#3)) =>
      [⟨false, s.reg 10#5 + 128#64, 8⟩]
  | .Make_instruction_C (.C_LD (20#5, .Cregidx 2#3, .Cregidx 5#3)) =>
      [⟨false, s.reg 10#5 + 160#64, 8⟩]
  | .Make_instruction_L (.LOAD (1368#12, .Regidx 10#5, .Regidx 13#5, false, 8)) =>
      [⟨false, s.reg 10#5 + 1368#64, 8⟩]
  | .Make_instruction_L (.LOAD (1376#12, .Regidx 10#5, .Regidx 14#5, false, 8)) =>
      [⟨false, s.reg 10#5 + 1376#64, 8⟩]
  | .Make_instruction_C (.C_SD (0#5, .Cregidx 3#3, .Cregidx 5#3)) =>
      [⟨true, s.reg 11#5, 8⟩]
  | _ => []

def cpuStep (s : CPU) (i : instruction) : CPU :=
  match i with
  | .Make_instruction_C (.C_LD (16#5, .Cregidx 2#3, .Cregidx 4#3)) =>
      cpuPut (cpuAdvance s 2) 12#5 (read64Mem s.mem (s.reg 10#5 + 128#64))
  | .Make_instruction_C (.C_LD (20#5, .Cregidx 2#3, .Cregidx 5#3)) =>
      cpuPut (cpuAdvance s 2) 13#5 (read64Mem s.mem (s.reg 10#5 + 160#64))
  | .Make_instruction_C (.C_SRLI (1#6, .Cregidx 5#3)) =>
      cpuPut (cpuAdvance s 2) 13#5 (s.reg 13#5 >>> 1)
  | .Make_instruction_C (.C_ADD (.Regidx 13#5, .Regidx 12#5)) =>
      cpuPut (cpuAdvance s 2) 13#5 (s.reg 13#5 + s.reg 12#5)
  | .Make_instruction_B (.BTYPE (10#13, .Regidx 12#5, .Regidx 13#5, .BLTU)) =>
      if (s.reg 13#5).toNat < (s.reg 12#5).toNat then { s with pc := s.pc + 10#64 } else cpuAdvance s 4
  | .Make_instruction_C (.C_SD (0#5, .Cregidx 3#3, .Cregidx 5#3)) =>
      { cpuAdvance s 2 with mem := store64Mem s.mem (s.reg 11#5) (s.reg 13#5) }
  | .Make_instruction_C (.C_LI (0#6, .Regidx 10#5)) =>
      cpuPut (cpuAdvance s 2) 10#5 0#64
  | .Make_instruction_C (.C_LI (4#6, .Regidx 10#5)) =>
      cpuPut (cpuAdvance s 2) 10#5 4#64
  | .Make_instruction_C (.C_JR (.Regidx 1#5)) =>
      { s with pc := s.reg 1#5 }
  | .Make_instruction_L (.LOAD (1368#12, .Regidx 10#5, .Regidx 13#5, false, 8)) =>
      cpuPut (cpuAdvance s 4) 13#5 (read64Mem s.mem (s.reg 10#5 + 1368#64))
  | .Make_instruction_L (.LOAD (1376#12, .Regidx 10#5, .Regidx 14#5, false, 8)) =>
      cpuPut (cpuAdvance s 4) 14#5 (read64Mem s.mem (s.reg 10#5 + 1376#64))
  | .Make_instruction_C (.C_LI (3#6, .Regidx 15#5)) =>
      cpuPut (cpuAdvance s 2) 15#5 3#64
  | .Make_instruction_M (.MUL (.Regidx 15#5, .Regidx 13#5, .Regidx 5#5,
      { result_part := .High, signed_rs1 := .Unsigned, signed_rs2 := .Unsigned })) =>
      cpuPut (cpuAdvance s 4) 5#5
        (BitVec.ofNat 64 (((s.reg 13#5).toNat * (s.reg 15#5).toNat) / 2 ^ 64))
  | .Make_instruction_B (.BTYPE (64#13, .Regidx 0#5, .Regidx 5#5, .BNE)) =>
      if s.reg 5#5 ≠ 0#64 then { s with pc := s.pc + 64#64 } else cpuAdvance s 4
  | .Make_instruction_M (.MUL (.Regidx 15#5, .Regidx 13#5, .Regidx 13#5,
      { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed })) =>
      cpuPut (cpuAdvance s 4) 13#5
        (BitVec.ofNat 64 (((s.reg 13#5).toNat * (s.reg 15#5).toNat) % 2 ^ 64))
  | .Make_instruction_M (.MUL (.Regidx 14#5, .Regidx 13#5, .Regidx 5#5,
      { result_part := .High, signed_rs1 := .Unsigned, signed_rs2 := .Unsigned })) =>
      cpuPut (cpuAdvance s 4) 5#5
        (BitVec.ofNat 64 (((s.reg 13#5).toNat * (s.reg 14#5).toNat) / 2 ^ 64))
  | .Make_instruction_B (.BTYPE (52#13, .Regidx 0#5, .Regidx 5#5, .BNE)) =>
      if s.reg 5#5 ≠ 0#64 then { s with pc := s.pc + 52#64 } else cpuAdvance s 4
  | .Make_instruction_M (.MUL (.Regidx 14#5, .Regidx 13#5, .Regidx 5#5,
      { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed })) =>
      cpuPut (cpuAdvance s 4) 5#5
        (BitVec.ofNat 64 (((s.reg 13#5).toNat * (s.reg 14#5).toNat) % 2 ^ 64))
  | .Make_instruction_R (.RTYPE (.Regidx 14#5, .Regidx 14#5, .Regidx 6#5, .ADD)) =>
      cpuPut (cpuAdvance s 4) 6#5 (s.reg 14#5 + s.reg 14#5)
  | .Make_instruction_B (.BTYPE (40#13, .Regidx 14#5, .Regidx 6#5, .BLTU)) =>
      if (s.reg 6#5).toNat < (s.reg 14#5).toNat then { s with pc := s.pc + 40#64 } else cpuAdvance s 4
  | .Make_instruction_R (.RTYPE (.Regidx 13#5, .Regidx 6#5, .Regidx 7#5, .ADD)) =>
      cpuPut (cpuAdvance s 4) 7#5 (s.reg 6#5 + s.reg 13#5)
  | .Make_instruction_B (.BTYPE (32#13, .Regidx 6#5, .Regidx 7#5, .BLTU)) =>
      if (s.reg 7#5).toNat < (s.reg 6#5).toNat then { s with pc := s.pc + 32#64 } else cpuAdvance s 4
  | .Make_instruction_B (.BTYPE (28#13, .Regidx 0#5, .Regidx 7#5, .BEQ)) =>
      if s.reg 7#5 = 0#64 then { s with pc := s.pc + 28#64 } else cpuAdvance s 4
  | .Make_instruction_D (.DIV (.Regidx 7#5, .Regidx 5#5, .Regidx 5#5, true)) =>
      cpuPut (cpuAdvance s 4) 5#5 (BitVec.ofNat 64 ((s.reg 5#5).toNat / (s.reg 7#5).toNat))
  | .Make_instruction_S (.SHIFTIOP (1#6, .Regidx 5#5, .Regidx 5#5, .SRLI)) =>
      cpuPut (cpuAdvance s 4) 5#5 (s.reg 5#5 >>> 1)
  | .Make_instruction_R (.RTYPE (.Regidx 5#5, .Regidx 12#5, .Regidx 13#5, .ADD)) =>
      cpuPut (cpuAdvance s 4) 13#5 (s.reg 12#5 + s.reg 5#5)
  | _ => s

private theorem cpuStep_cld_delay (s : CPU) :
    cpuStep s i_cld_delay = cpuPut (cpuAdvance s 2) 12#5 (read64Mem s.mem (s.reg 10#5 + 128#64)) := rfl
private theorem cpuStep_cld_churn (s : CPU) :
    cpuStep s i_cld_churn = cpuPut (cpuAdvance s 2) 13#5 (read64Mem s.mem (s.reg 10#5 + 160#64)) := rfl
private theorem cpuStep_csrli (s : CPU) :
    cpuStep s i_csrli = cpuPut (cpuAdvance s 2) 13#5 (s.reg 13#5 >>> 1) := rfl
private theorem cpuStep_cadd (s : CPU) :
    cpuStep s i_cadd = cpuPut (cpuAdvance s 2) 13#5 (s.reg 13#5 + s.reg 12#5) := rfl
private theorem cpuStep_bltu_a3_a2 (s : CPU) :
    cpuStep s i_bltu_a3_a2 =
      if (s.reg 13#5).toNat < (s.reg 12#5).toNat then { s with pc := s.pc + 10#64 } else cpuAdvance s 4 := rfl
private theorem cpuStep_bne1 (s : CPU) :
    cpuStep s i_bne1 =
      if s.reg 5#5 ≠ 0#64 then { s with pc := s.pc + 64#64 } else cpuAdvance s 4 := rfl
private theorem cpuStep_bne2 (s : CPU) :
    cpuStep s i_bne2 =
      if s.reg 5#5 ≠ 0#64 then { s with pc := s.pc + 52#64 } else cpuAdvance s 4 := rfl
private theorem cpuStep_bltu_2c (s : CPU) :
    cpuStep s i_bltu_2c =
      if (s.reg 6#5).toNat < (s.reg 14#5).toNat then { s with pc := s.pc + 40#64 } else cpuAdvance s 4 := rfl
private theorem cpuStep_bltu_den (s : CPU) :
    cpuStep s i_bltu_den =
      if (s.reg 7#5).toNat < (s.reg 6#5).toNat then { s with pc := s.pc + 32#64 } else cpuAdvance s 4 := rfl
private theorem cpuStep_beq_den (s : CPU) :
    cpuStep s i_beq_den =
      if s.reg 7#5 = 0#64 then { s with pc := s.pc + 28#64 } else cpuAdvance s 4 := rfl
private theorem cpuStep_csd (s : CPU) :
    cpuStep s i_csd = { cpuAdvance s 2 with mem := store64Mem s.mem (s.reg 11#5) (s.reg 13#5) } := rfl
private theorem cpuStep_csd_reg (s : CPU) (r : Reg) : (cpuStep s i_csd).reg r = s.reg r := rfl
private theorem cpuStep_li0 (s : CPU) : cpuStep s i_li0 = cpuPut (cpuAdvance s 2) 10#5 0#64 := rfl
private theorem cpuStep_li4 (s : CPU) : cpuStep s i_li4 = cpuPut (cpuAdvance s 2) 10#5 4#64 := rfl
private theorem cpuStep_jr (s : CPU) : cpuStep s i_jr = { s with pc := s.reg 1#5 } := rfl
private theorem cpuStep_ld_eg (s : CPU) :
    cpuStep s i_ld_eg = cpuPut (cpuAdvance s 4) 13#5 (read64Mem s.mem (s.reg 10#5 + 1368#64)) := rfl
private theorem cpuStep_ld_con (s : CPU) :
    cpuStep s i_ld_con = cpuPut (cpuAdvance s 4) 14#5 (read64Mem s.mem (s.reg 10#5 + 1376#64)) := rfl
private theorem cpuStep_cli3 (s : CPU) :
    cpuStep s i_cli3 = cpuPut (cpuAdvance s 2) 15#5 3#64 := rfl
private theorem cpuStep_mulhu_3e (s : CPU) :
    cpuStep s i_mulhu_3e = cpuPut (cpuAdvance s 4) 5#5
      (BitVec.ofNat 64 (((s.reg 13#5).toNat * (s.reg 15#5).toNat) / 2 ^ 64)) := rfl
private theorem cpuStep_mul_3e (s : CPU) :
    cpuStep s i_mul_3e = cpuPut (cpuAdvance s 4) 13#5
      (BitVec.ofNat 64 (((s.reg 13#5).toNat * (s.reg 15#5).toNat) % 2 ^ 64)) := rfl
private theorem cpuStep_mulhu_3ec (s : CPU) :
    cpuStep s i_mulhu_3ec = cpuPut (cpuAdvance s 4) 5#5
      (BitVec.ofNat 64 (((s.reg 13#5).toNat * (s.reg 14#5).toNat) / 2 ^ 64)) := rfl
private theorem cpuStep_mul_3ec (s : CPU) :
    cpuStep s i_mul_3ec = cpuPut (cpuAdvance s 4) 5#5
      (BitVec.ofNat 64 (((s.reg 13#5).toNat * (s.reg 14#5).toNat) % 2 ^ 64)) := rfl
private theorem cpuStep_add_2c (s : CPU) :
    cpuStep s i_add_2c = cpuPut (cpuAdvance s 4) 6#5 (s.reg 14#5 + s.reg 14#5) := rfl
private theorem cpuStep_add_den (s : CPU) :
    cpuStep s i_add_den = cpuPut (cpuAdvance s 4) 7#5 (s.reg 6#5 + s.reg 13#5) := rfl
private theorem cpuStep_divu (s : CPU) :
    cpuStep s i_divu = cpuPut (cpuAdvance s 4) 5#5
      (BitVec.ofNat 64 ((s.reg 5#5).toNat / (s.reg 7#5).toNat)) := rfl
private theorem cpuStep_srli1 (s : CPU) :
    cpuStep s i_srli1 = cpuPut (cpuAdvance s 4) 5#5 (s.reg 5#5 >>> 1) := rfl
private theorem cpuStep_add_res (s : CPU) :
    cpuStep s i_add_res = cpuPut (cpuAdvance s 4) 13#5 (s.reg 12#5 + s.reg 5#5) := rfl

abbrev SailWalk := GenericSailWalk instRet dataAccessesAt cpuStep

private theorem SailWalk.unique {canRead : Addr → Nat → Bool}
    {m m₁' m₂' : SailMachine} {s s₁' s₂' : CPU} {evs₁ evs₂ : List Event}
    (w₁ : SailWalk canRead m s m₁' s₁' evs₁)
    (w₂ : SailWalk canRead m s m₂' s₂' evs₂) :
    m₁' = m₂' ∧ s₁' = s₂' ∧ evs₁ = evs₂ :=
  GenericSailWalk.unique w₁ w₂

def HasImage (e : Env) (v : Variant) : Prop :=
  let isGloas := decide (v.imageIdx ≠ 0)
  e.textBytes = forkTextBytes isGloas ∧
  e.entryOffset = 0 ∧
  e.board = ScalarBoard e.sail ∧
  e.view = StateAgrees e.canRead e.sail e.cpu ∧
  e.placed = (RAMWindow e.base (forkTextBytes isGloas + 2) ∧ e.base.toNat % 4 = 0 ∧
    (∀ i < forkTextBytes isGloas, e.cpu.mem (e.base + BitVec.ofNat 64 i) = linkedByte isGloas i) ∧
    (e.canRead (e.base + BitVec.ofNat 64 (forkTextBytes isGloas)) 1 = true ∧
     e.canRead (e.base + BitVec.ofNat 64 (forkTextBytes isGloas + 1)) 1 = true)) ∧
  e.imageRead = (∀ p, Within e.base.toNat (forkTextBytes isGloas) p → e.canRead p 1 = true) ∧
  (∀ p, e.canRead p 1 = true → RAMWindow p 1) ∧
  e.execRun = SailWalk e.canRead

def fixEnv (e : Env) : Prop :=
  ∃ v ∈ variants, HasImage e v

def ForkMatch (e : Env) (fk : Fork) : Prop :=
  ∃ v ∈ variants, v.fork = some fk ∧ HasImage e v

private theorem variant_imageIdx_eq {v : Variant} (hv : v ∈ variants) {fk : Fork}
    (hfk : v.fork = some fk) : decide (v.imageIdx ≠ 0) = decide (fk = .gloas) := by
  simp only [variants, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> cases hfk <;> rfl

def machine : Lantern.Contract.Machine Args :=
  let base := Lantern.Proofs.RISCV64.Contract.machine spec argsList fixEnv
  { base with admissible := fun e m a => base.admissible e m a ∧ ForkMatch e a.fork }

/-! ### Arithmetic, Memory, and Fetch Helpers -/

private theorem mult_unsigned_high (x y : BitVec 64) :
    mult_to_bits_half (l := 64) .Unsigned .Unsigned x y .High =
      BitVec.ofNat 64 ((x.toNat * y.toNat) / 2 ^ 64) := by
  unfold mult_to_bits_half to_bits_truncate Sail.get_slice_int Sail.BitVec.extractLsb BitVec.extractLsb
  dsimp only [Sail.BitVec.toNatInt]
  have hx : x.toNat < 2 ^ 64 := x.isLt
  have hy : y.toNat < 2 ^ 64 := y.isLt
  have hp : x.toNat * y.toNat < 2 ^ 128 := by
    have : x.toNat * y.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hp129 : x.toNat * y.toNat < 2 ^ 129 := by omega
  apply BitVec.eq_of_toNat_eq
  have hcast : Int.ofNat x.toNat * Int.ofNat y.toNat = ((x.toNat * y.toNat : Nat) : Int) := by
    simp [Int.ofNat_eq_natCast, Int.natCast_mul]
  have hn1 : (0 + (2 * ((64 : Nat) : Int)).toNat + 1) = 129 := rfl
  have hn2 : (2 * ((64 : Nat) : Int)).toNat = 128 := rfl
  have hn3 : ((2 * ((64 : Nat) : Int) - 1).toNat - 64 + 1) = 64 := rfl
  rw [hcast, hn1, hn2, hn3, BitVec.ofInt_natCast]
  have h129 : (BitVec.ofNat 129 (x.toNat * y.toNat)).toNat = x.toNat * y.toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp129]
  have h128 : (BitVec.extractLsb' 0 128 (BitVec.ofNat 129 (x.toNat * y.toNat))).toNat = x.toNat * y.toNat := by
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, h129, Nat.mod_eq_of_lt hp]
  rw [BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, h128, Nat.shiftRight_eq_div_pow,
    BitVec.toNat_ofNat]
  have hq : (x.toNat * y.toNat) / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul (by omega)
  rw [Nat.mod_eq_of_lt hq, Nat.mod_eq_of_lt hq]

private theorem toInt_emod_64 (x : BitVec 64) :
    x.toInt % (2 ^ 64 : Int) = (x.toNat : Int) % (2 ^ 64 : Int) := by
  rw [BitVec.toInt_eq_toNat_cond]
  split
  · rfl
  · simp

private theorem mult_signed_low (x y : BitVec 64) :
    mult_to_bits_half (l := 64) .Signed .Signed x y .Low =
      BitVec.ofNat 64 ((x.toNat * y.toNat) % 2 ^ 64) := by
  unfold mult_to_bits_half to_bits_truncate Sail.get_slice_int Sail.BitVec.extractLsb BitVec.extractLsb
  dsimp only
  apply BitVec.eq_of_toNat_eq
  have hn1 : (0 + (2 * ((64 : Nat) : Int)).toNat + 1) = 129 := rfl
  have hn2 : (2 * ((64 : Nat) : Int)).toNat = 128 := rfl
  have hn3 : ((((64 : Nat) : Int) - 1).toNat - 0 + 1) = 64 := rfl
  rw [hn1, hn2, hn3]
  rw [BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, BitVec.extractLsb'_toNat,
    Nat.shiftRight_zero, Nat.shiftRight_zero, BitVec.toNat_ofInt]
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 64 ∣ 2 ^ 128)]
  rw [BitVec.toNat_ofNat, Nat.mod_mod, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))]
  have hnonneg : 0 ≤ x.toInt * y.toInt % (2 ^ 129 : Int) :=
    Int.emod_nonneg _ (by decide)
  have hz : (x.toInt * y.toInt % (2 ^ 129 : Int)) % (2 ^ 64 : Int) =
      ((x.toNat * y.toNat : Nat) : Int) % (2 ^ 64 : Int) := by
    rw [Int.emod_emod_of_dvd _ (by decide : (2 ^ 64 : Int) ∣ 2 ^ 129),
      Int.mul_emod, toInt_emod_64 x, toInt_emod_64 y, ← Int.mul_emod, ← Int.natCast_mul]
  have hlhs : (((x.toInt * y.toInt % (2 ^ 129 : Int)).toNat % 2 ^ 64 : Nat) : Int) =
      (x.toInt * y.toInt % (2 ^ 129 : Int)) % (2 ^ 64 : Int) := by
    rw [Int.natCast_emod, Int.toNat_of_nonneg hnonneg]; rfl
  have hrhs : ((((x.toNat * y.toNat) % 2 ^ 64) : Nat) : Int) =
      ((x.toNat * y.toNat : Nat) : Int) % (2 ^ 64 : Int) := by
    rw [Int.natCast_emod]; rfl
  exact Int.ofNat.inj (hlhs.trans (hz.trans hrhs.symm))

private theorem mulhu_eq_zero_iff (x y : Nat) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    BitVec.ofNat 64 ((x * y) / 2 ^ 64) = 0#64 ↔ x * y < 2 ^ 64 := by
  have : (2 ^ 64 - 1) * (2 ^ 64 - 1) < 2 ^ 64 * 2 ^ 64 := by decide
  have hle : x * y ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul (by omega) (by omega)
  have hprod : x * y < 2 ^ 64 * 2 ^ 64 := by omega
  have hq : (x * y) / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul hprod
  constructor
  · intro h
    have hnat : (BitVec.ofNat 64 ((x * y) / 2 ^ 64)).toNat = 0 := by rw [h]; rfl
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq] at hnat
    rcases Nat.lt_or_ge (x * y) (2 ^ 64) with hlt | hge
    · exact hlt
    · have : 1 ≤ (x * y) / 2 ^ 64 := Nat.div_pos hge (by decide)
      omega
  · intro hlt
    rw [Nat.div_eq_of_lt hlt]

private theorem add_wrap_lt_iff (x y : Nat) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (BitVec.ofNat 64 x + BitVec.ofNat 64 y).toNat < x ↔ 2 ^ 64 ≤ x + y := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
  by_cases hsum : x + y < 2 ^ 64
  · rw [Nat.mod_eq_of_lt hsum]; omega
  · have hwrap : (x + y) % 2 ^ 64 = x + y - 2 ^ 64 := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hwrap]; omega

private theorem add_wrap_lt_iff_r (x y : Nat) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (BitVec.ofNat 64 y + BitVec.ofNat 64 x).toNat < x ↔ 2 ^ 64 ≤ x + y := by
  rw [BitVec.add_comm]; exact add_wrap_lt_iff x y hx hy

private theorem shr1_eq_div2 (x : Nat) (hx : x < 2 ^ 64) :
    BitVec.ofNat 64 x >>> 1 = BitVec.ofNat 64 (x / 2) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ushiftRight, Nat.mod_eq_of_lt hx,
    Nat.mod_eq_of_lt (by omega : x / 2 < 2 ^ 64), Nat.shiftRight_eq_div_pow]

private theorem img_read2 {isGloas : Bool} {base : Addr} {mem : Lantern.Reference.Memory}
    (himg : ∀ i < forkTextBytes isGloas, mem (base + BitVec.ofNat 64 i) = linkedByte isGloas i)
    (off : Nat) (hoff : off + 2 ≤ forkTextBytes isGloas) :
    readValue mem (base + BitVec.ofNat 64 off) 2 = lHalf isGloas off := by
  simp only [readValue, readValue.eq_1, lHalf]
  have h1 : base + BitVec.ofNat 64 off + 1#64 = base + BitVec.ofNat 64 (off + 1) := by
    rw [BitVec.add_assoc, show BitVec.ofNat 64 off + 1#64 = BitVec.ofNat 64 (off + 1) from by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]]
  rw [h1, himg (off + 1) (by omega), himg off (by omega)]

private theorem img_read4 {isGloas : Bool} {base : Addr} {mem : Lantern.Reference.Memory}
    (himg : ∀ i < forkTextBytes isGloas, mem (base + BitVec.ofNat 64 i) = linkedByte isGloas i)
    (off : Nat) (hoff : off + 4 ≤ forkTextBytes isGloas) :
    readValue mem (base + BitVec.ofNat 64 off) 4 = lWord isGloas off := by
  simp only [readValue, lWord]
  have h1 : base + BitVec.ofNat 64 off + 1#64 = base + BitVec.ofNat 64 (off + 1) := by
    rw [BitVec.add_assoc, show BitVec.ofNat 64 off + 1#64 = BitVec.ofNat 64 (off + 1) from by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]]
  have h2 : base + BitVec.ofNat 64 off + 1#64 + 1#64 = base + BitVec.ofNat 64 (off + 2) := by
    rw [h1, BitVec.add_assoc, show BitVec.ofNat 64 (off + 1) + 1#64 = BitVec.ofNat 64 (off + 2) from by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]]
  have h3 : base + BitVec.ofNat 64 off + 1#64 + 1#64 + 1#64 = base + BitVec.ofNat 64 (off + 3) := by
    rw [h2, BitVec.add_assoc, show BitVec.ofNat 64 (off + 2) + 1#64 = BitVec.ofNat 64 (off + 3) from by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]]
  rw [h3, h2, h1, himg (off + 3) (by omega), himg (off + 2) (by omega),
    himg (off + 1) (by omega), himg off (by omega)]

private theorem canReadSpan_of {canRead : Addr → Nat → Bool} {a : Addr} :
    ∀ k : Nat, (∀ j < k, canRead (a + BitVec.ofNat 64 j) 1 = true) →
      canReadSpan canRead a k = true := by
  intro k h
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    simp only [canReadSpan, Bool.and_eq_true]
    refine ⟨by simpa [BitVec.add_zero] using h 0 (by omega), ih (a := a + 1#64) fun j hj => ?_⟩
    rw [BitVec.add_assoc, show (1#64 : BitVec 64) + BitVec.ofNat 64 j = BitVec.ofNat 64 (j + 1) from by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega]
    exact h (j + 1) (by omega)

private theorem fetch_map {canRead : Addr → Nat → Bool} (isGloas : Bool)
    (base : Addr) (himgRead : ∀ q, Within base.toNat (forkTextBytes isGloas) q → canRead q 1 = true)
    (hpad : canRead (base + BitVec.ofNat 64 (forkTextBytes isGloas)) 1 = true ∧
      canRead (base + BitVec.ofNat 64 (forkTextBytes isGloas + 1)) 1 = true)
    (hwin : RAMWindow base (forkTextBytes isGloas + 2))
    (off k : Nat) (hk : off + k ≤ forkTextBytes isGloas + 2) :
    canReadSpan canRead (base + BitVec.ofNat 64 off) k = true := by
  apply canReadSpan_of
  intro j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  by_cases hlt : off + j < forkTextBytes isGloas
  · apply himgRead
    unfold Within
    have hno := hwin.noWrap
    have hnat : (base + BitVec.ofNat 64 (off + j)).toNat = base.toNat + (off + j) := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by cases isGloas <;> simp [forkTextBytes] at hlt ⊢ <;> omega),
        Nat.mod_eq_of_lt (by omega)]
    rw [hnat]; omega
  · rcases (by omega : off + j = forkTextBytes isGloas ∨ off + j = forkTextBytes isGloas + 1) with h | h
    · rw [h]; exact hpad.1
    · rw [h]; exact hpad.2

private theorem pc_mod2 (isGloas : Bool) (base : Addr) (hba : base.toNat % 4 = 0)
    (hwin : RAMWindow base (forkTextBytes isGloas + 2))
    (off : Nat) (hoff : off < forkTextBytes isGloas) (heven : off % 2 = 0) :
    (base + BitVec.ofNat 64 off).toNat % 2 = 0 := by
  have hno := hwin.noWrap
  have hlt : off < 2 ^ 64 := by cases isGloas <;> simp [forkTextBytes] at hoff <;> omega
  have hlt2 : base.toNat + off < 2 ^ 64 := by cases isGloas <;> simp [forkTextBytes] at hno hoff <;> omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hlt2]
  omega

private theorem ramWindow8_of {canRead : Addr → Nat → Bool} {a : Addr}
    (hfit : a.toNat + 8 ≤ 2 ^ 64)
    (hrw : ∀ p, canRead p 1 = true → RAMWindow p 1)
    (hc : ∀ j < 8, canRead (a + BitVec.ofNat 64 j) 1 = true) :
    RAMWindow a 8 := by
  have w0 := hrw (a + 0#64) (hc 0 (by omega))
  have w7 := hrw (a + 7#64) (hc 7 (by omega))
  rw [BitVec.add_zero] at w0
  have h7 : (a + 7#64).toNat = a.toNat + 7 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  unfold RAMWindow at w0 w7 ⊢
  rw [h7] at w7
  omega

private theorem exec_MUL_run (m : SailMachine) (s : CPU) (hagree : RegistersAgree m s)
    (rs2 rs1 rd : Reg) (op : mul_op) :
    (executeSupported (.Make_instruction_M (.MUL (.Regidx rs2, .Regidx rs1, .Regidx rd, op)))).run m =
      .ok (.Retire_Success ())
        (writeGpr m rd (mult_to_bits_half (l := 64) op.signed_rs1 op.signed_rs2
          (s.reg rs1) (s.reg rs2) op.result_part)) := by
  change (execute_MUL (.Regidx rs2) (.Regidx rs1) (.Regidx rd) op).run m = _
  unfold execute_MUL
  simp [run_map, run_readGpr m s hagree, run_writeGpr, Functions.xlen, RETIRE_SUCCESS]

private theorem exec_DIVU (m : SailMachine) (s : CPU) (hagree : RegistersAgree m s)
    (rs2 rs1 rd : Reg) (hnz : s.reg rs2 ≠ 0#64) :
    let v : Addr := BitVec.ofNat 64 ((s.reg rs1).toNat / (s.reg rs2).toNat)
    (executeSupported (.Make_instruction_D (.DIV (.Regidx rs2, .Regidx rs1, .Regidx rd, true)))).run m =
      .ok (.Retire_Success ()) (writeGpr m rd v) := by
  have hnz_int : Sail.BitVec.toNatInt (s.reg rs2) ≠ (0 : Int) := by
    intro h0
    apply hnz
    apply BitVec.eq_of_toNat_eq
    exact Int.ofNat.inj h0
  have hdiv_lt : (s.reg rs1).toNat / (s.reg rs2).toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (s.reg rs1).isLt
  have htrunc : to_bits_truncate (l := 64)
      (Int.tdiv (Sail.BitVec.toNatInt (s.reg rs1)) (Sail.BitVec.toNatInt (s.reg rs2))) =
      BitVec.ofNat 64 ((s.reg rs1).toNat / (s.reg rs2).toNat) := by
    apply BitVec.eq_of_toNat_eq
    have htdiv : Int.tdiv (Sail.BitVec.toNatInt (s.reg rs1)) (Sail.BitVec.toNatInt (s.reg rs2)) =
        (((s.reg rs1).toNat / (s.reg rs2).toNat : Nat) : Int) := by
      change Int.tdiv (Int.ofNat (s.reg rs1).toNat) (Int.ofNat (s.reg rs2).toNat) = _
      rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, ← Int.ofNat_tdiv]
    rw [htdiv]
    simp only [to_bits_truncate, Sail.get_slice_int, BitVec.extractLsb', BitVec.toNat_ofNat,
      Nat.shiftRight_zero, BitVec.toNat_ofInt]
    have hdiv_int : (((s.reg rs1).toNat / (s.reg rs2).toNat : Nat) : Int) <
        ((2 ^ (0 + 64 + 1) : Nat) : Int) := by
      exact_mod_cast Nat.lt_trans hdiv_lt (by decide)
    rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) hdiv_int, Int.toNat_natCast, Nat.mod_eq_of_lt hdiv_lt]
  simp [executeSupported, executeScalar, execute_DIV, run_map, run_readGpr m s hagree,
    run_writeGpr, hnz_int, Functions.not, htrunc, RETIRE_SUCCESS]

/-! ### Generic Compressed & Base Step Helpers -/

private theorem step_base_gpr {canRead : Addr → Nat → Bool} (isGloas : Bool)
    (m : SailMachine) (s : CPU) (base : Addr) (off : Nat)
    (hoff : off + 4 ≤ forkTextBytes isGloas) (heven : off % 2 = 0)
    (w : BitVec 32) (lw : lWord isGloas off = w) (hrvc_false : isRVC (lHalf isGloas off) = false)
    (ins : instruction) (hdec : (ext_decode w).run m = .ok ins m)
    (rd : Reg) (v : Addr)
    (hexec : (executeSupported ins).run (setNextPC m (cpuAdvance s 4).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (cpuAdvance s 4).pc) rd v))
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base (forkTextBytes isGloas + 2)) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < forkTextBytes isGloas, s.mem (base + BitVec.ofNat 64 i) = linkedByte isGloas i)
    (himgRead : ∀ q, Within base.toNat (forkTextBytes isGloas) q → canRead q 1 = true)
    (hpad : canRead (base + BitVec.ofNat 64 (forkTextBytes isGloas)) 1 = true ∧
      canRead (base + BitVec.ofNat 64 (forkTextBytes isGloas + 1)) 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hcpu : cpuStep s ins = cpuPut (cpuAdvance s 4) rd v) :
    ∃ m', stepScalar.run m = .ok (some ins) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s ins) := by
  have hpc_m2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 isGloas base hba hwin off (by omega) heven
  have hwin4 : RAMWindow s.pc 4 := by rw [hpc]; exact hwin.offset (k := off) (size := 4) (by omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := by
    intro _; rw [hpc]; exact fetch_map isGloas base himgRead hpad hwin off 4 (by omega)
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := by
    intro _; rw [hpc]; exact fetch_map isGloas base himgRead hpad hwin off 2 (by omega)
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := by
    intro _
    rw [hpc, BitVec.add_assoc, show BitVec.ofNat 64 off + 2#64 = BitVec.ofNat 64 (off + 2) from by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]]
    exact fetch_map isGloas base himgRead hpad hwin (off + 2) 2 (by omega)
  have hread4 : readValue s.mem s.pc 4 = w := by rw [hpc, img_read4 himg off hoff, lw]
  have hnotrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, img_read2 himg off (by omega)]; exact hrvc_false
  obtain ⟨m', hm', hb', hag'⟩ := retire_gpr m s hagree hboard 4 ins rd v hexec
  refine ⟨m', stepScalar_base m m' s hagree hboard hpc_m2 hwin4 hmap4 hmap2a hmap2b
    w hread4 hnotrvc ins hdec hm', hb', ?_⟩
  rw [hcpu]; exact hag'

private theorem step_rvc_gpr_exp {canRead : Addr → Nat → Bool} (isGloas : Bool)
    (m : SailMachine) (s : CPU) (base : Addr) (off : Nat)
    (hoff : off + 2 ≤ forkTextBytes isGloas) (heven : off % 2 = 0)
    (hw : BitVec 16) (lh : lHalf isGloas off = hw) (hrvc : isRVC hw = true)
    (ins exp : instruction) (hdec : (ext_decode_compressed hw).run m = .ok ins m)
    (rd : Reg) (v : Addr)
    (hexp : (executeSupported ins).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp) (setNextPC m (cpuAdvance s 2).pc))
    (hexec : (executeSupported exp).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (cpuAdvance s 2).pc) rd v))
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base (forkTextBytes isGloas + 2)) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < forkTextBytes isGloas, s.mem (base + BitVec.ofNat 64 i) = linkedByte isGloas i)
    (himgRead : ∀ q, Within base.toNat (forkTextBytes isGloas) q → canRead q 1 = true)
    (hpad : canRead (base + BitVec.ofNat 64 (forkTextBytes isGloas)) 1 = true ∧
      canRead (base + BitVec.ofNat 64 (forkTextBytes isGloas + 1)) 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hcpu : cpuStep s ins = cpuPut (cpuAdvance s 2) rd v) :
    ∃ m', stepScalar.run m = .ok (some ins) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s ins) := by
  have hft2 : off + 4 ≤ forkTextBytes isGloas + 2 := by omega
  have hpc_m2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 isGloas base hba hwin off (by omega) heven
  have hwin2 : RAMWindow s.pc 2 := by rw [hpc]; exact hwin.offset (k := off) (size := 2) (by omega)
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := by
    intro _; rw [hpc]; exact hwin.offset (k := off) (size := 4) hft2
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := by
    intro _; rw [hpc]; exact fetch_map isGloas base himgRead hpad hwin off 2 (by omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := by
    intro _; rw [hpc]; exact fetch_map isGloas base himgRead hpad hwin off 4 hft2
  have hread2 : readValue s.mem s.pc 2 = hw := by rw [hpc, img_read2 himg off hoff, lh]
  obtain ⟨m', hm', hb', hag'⟩ := retire_gpr_expanded m s hagree hboard 2 ins exp rd v hexp hexec
  refine ⟨m', stepScalar_rvc m m' s hagree hboard hpc_m2 hwin2 hwin4 hmap2 hmap4
    hw hread2 hrvc ins hdec hm', hb', ?_⟩
  rw [hcpu]; exact hag'

private theorem step_base_branch {canRead : Addr → Nat → Bool} (isGloas : Bool)
    (m : SailMachine) (s : CPU) (base : Addr) (off : Nat)
    (hoff : off + 4 ≤ forkTextBytes isGloas) (heven : off % 2 = 0)
    (w : BitVec 32) (lw : lWord isGloas off = w) (hrvc_false : isRVC (lHalf isGloas off) = false)
    (ins : instruction) (hdec : (ext_decode w).run m = .ok ins m)
    (taken : Bool) (target : Addr)
    (hexec : (executeSupported ins).run (setNextPC m (cpuAdvance s 4).pc) =
      .ok (.Retire_Success ())
        (if taken = true then setNextPC (setNextPC m (cpuAdvance s 4).pc) target
         else setNextPC m (cpuAdvance s 4).pc))
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base (forkTextBytes isGloas + 2)) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < forkTextBytes isGloas, s.mem (base + BitVec.ofNat 64 i) = linkedByte isGloas i)
    (himgRead : ∀ q, Within base.toNat (forkTextBytes isGloas) q → canRead q 1 = true)
    (hpad : canRead (base + BitVec.ofNat 64 (forkTextBytes isGloas)) 1 = true ∧
      canRead (base + BitVec.ofNat 64 (forkTextBytes isGloas + 1)) 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hcpu : cpuStep s ins = if taken = true then { s with pc := target } else cpuAdvance s 4) :
    ∃ m', stepScalar.run m = .ok (some ins) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s ins) := by
  have hpc_m2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 isGloas base hba hwin off (by omega) heven
  have hwin4 : RAMWindow s.pc 4 := by rw [hpc]; exact hwin.offset (k := off) (size := 4) (by omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := by
    intro _; rw [hpc]; exact fetch_map isGloas base himgRead hpad hwin off 4 (by omega)
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := by
    intro _; rw [hpc]; exact fetch_map isGloas base himgRead hpad hwin off 2 (by omega)
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := by
    intro _
    rw [hpc, BitVec.add_assoc, show BitVec.ofNat 64 off + 2#64 = BitVec.ofNat 64 (off + 2) from by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]]
    exact fetch_map isGloas base himgRead hpad hwin (off + 2) 2 (by omega)
  have hread4 : readValue s.mem s.pc 4 = w := by rw [hpc, img_read4 himg off hoff, lw]
  have hnotrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, img_read2 himg off (by omega)]; exact hrvc_false
  obtain ⟨m', hm', hb', hag'⟩ := retire_branch m s hagree hboard 4 ins taken target hexec
  refine ⟨m', stepScalar_base m m' s hagree hboard hpc_m2 hwin4 hmap4 hmap2a hmap2b
    w hread4 hnotrvc ins hdec hm', hb', ?_⟩
  rw [hcpu]; cases taken <;> exact hag'

private theorem step_csd_at {canRead : Addr → Nat → Bool} (isGloas : Bool)
    (m : SailMachine) (s : CPU) (base : Addr) (off : Nat)
    (hoff : off = if isGloas then 0x48 else 0x0c)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base (forkTextBytes isGloas + 2)) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < forkTextBytes isGloas, s.mem (base + BitVec.ofNat 64 i) = linkedByte isGloas i)
    (himgRead : ∀ q, Within base.toNat (forkTextBytes isGloas) q → canRead q 1 = true)
    (hpad : canRead (base + BitVec.ofNat 64 (forkTextBytes isGloas)) 1 = true ∧
      canRead (base + BitVec.ofNat 64 (forkTextBytes isGloas + 1)) 1 = true)
    (hrw : ∀ q, canRead q 1 = true → RAMWindow q 1)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (a : Args) (hout_fit : Fits a.out 8) (hout_al : a.out % 8 = 0)
    (ha1 : s.reg 11#5 = addr a.out)
    (hperm : ∀ j < 8, canRead (addr a.out + BitVec.ofNat 64 j) 1 = true) :
    ∃ m', stepScalar.run m = .ok (some i_csd) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i_csd) := by
  subst hoff
  have hpc_m2 : s.pc.toNat % 2 = 0 := by
    rw [hpc]; cases isGloas <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      exact pc_mod2 _ base hba hwin _ (by simp [forkTextBytes]) (by decide)
  have hwin2 : RAMWindow s.pc 2 := by
    rw [hpc]; cases isGloas <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      exact hwin.offset (size := 2) (by simp [forkTextBytes])
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := by
    intro _; rw [hpc]; cases isGloas <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      exact hwin.offset (size := 4) (by simp [forkTextBytes])
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := by
    intro _; rw [hpc]; cases isGloas <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      exact fetch_map _ base himgRead hpad hwin _ 2 (by simp [forkTextBytes])
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := by
    intro _; rw [hpc]; cases isGloas <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      exact fetch_map _ base himgRead hpad hwin _ 4 (by simp [forkTextBytes])
  have hread2 : readValue s.mem s.pc 2 = 0xe194#16 := by
    rw [hpc]; cases isGloas
    · simp only [Bool.false_eq_true, ↓reduceIte]; rw [img_read2 himg 0x0c (by simp [forkTextBytes]), lh0_0c]
    · simp only [↓reduceIte]; rw [img_read2 himg 0x48 (by simp [forkTextBytes]), lh1_48]
  have hrvc : isRVC 0xe194#16 = true := by decide
  have hdec := dec_csd m hboard
  have hadd : s.reg 11#5 + (0#12 : BitVec 12).signExtend 64 = addr a.out := by
    rw [ha1, show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
  have hwin_out : RAMWindow (s.reg 11#5 + (0#12 : BitVec 12).signExtend 64) 8 := by
    rw [hadd]
    refine ramWindow8_of ?_ hrw hperm
    dsimp only [addr, Lantern.Reference.addr]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hout_fit; omega : a.out < 2 ^ 64)]
    unfold Fits at hout_fit; omega
  have hal_out : (s.reg 11#5 + (0#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [hadd]; dsimp only [addr, Lantern.Reference.addr]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hout_fit; omega : a.out < 2 ^ 64)]
    exact hout_al
  let pcNext := (cpuAdvance s 2).pc
  let next := setNextPC m pcNext
  have hbdNext := hboard.of_system (SystemRegistersAgree.setNextPC m pcNext)
  have hrgNext := hagree.regs.next pcNext
  have hrmNext := hagree.ram.of_mem_eq (after := next) rfl
  obtain ⟨written, hexec, hregs, hram'⟩ :=
    execute_STORE8_RAM next s 13#5 11#5 0#12 hbdNext hrgNext hrmNext hwin_out hal_out
  have hret_s : (retireScalar 2 i_csd).run m = .ok true (setPC written pcNext) := by
    have hexp : (executeSupported i_csd).run next =
        .ok (.ExecuteAs (.Make_instruction_S (.STORE (0#12, .Regidx 13#5, .Regidx 11#5, 8)))) next := by
      dsimp only [executeSupported, executeScalar, i_csd]
      simp [creg2reg_idx, zero_extend, Sail.BitVec.zeroExtend]
    dsimp only [next, pcNext] at hexp hexec
    simp only [retireScalar, run_bind, run_get_arch_pc m s hagree.regs, run_set_next_pc, ← cpuAdvance_pc]
    simp only [hexp, run_bind, hexec, run_pure]
    dsimp only [pcNext]
    rw [run_tick_pc _ (cpuAdvance s 2).pc (by rw [hregs]; exact lookup_setNextPC m _)]
  have hb' : ScalarBoard (setPC written pcNext) :=
    (hbdNext.of_regs_eq hregs).of_system (SystemRegistersAgree.setPC written pcNext)
  have hag' : StateAgrees canRead (setPC written pcNext) (cpuStep s i_csd) := by
    have hr := (SailData.RegistersAgree.of_regs_eq hrgNext hregs).setPC pcNext
    refine ⟨⟨hr.pc, hr.gprs⟩, ?_⟩
    rw [cpuStep_csd]; unfold store64Mem
    simpa [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero] using
      hram'.of_mem_eq (after := setPC written pcNext) rfl
  exact ⟨setPC written pcNext, stepScalar_rvc m (setPC written pcNext) s hagree hboard hpc_m2
    hwin2 hwin4 hmap2 hmap4 0xe194#16 hread2 hrvc i_csd hdec hret_s, hb', hag'⟩

private theorem step_li0_at {canRead : Addr → Nat → Bool} (isGloas : Bool)
    (m : SailMachine) (s : CPU) (base : Addr) (off : Nat)
    (hoff : off = if isGloas then 0x4a else 0x0e)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base (forkTextBytes isGloas + 2)) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < forkTextBytes isGloas, s.mem (base + BitVec.ofNat 64 i) = linkedByte isGloas i)
    (himgRead : ∀ q, Within base.toNat (forkTextBytes isGloas) q → canRead q 1 = true)
    (hpad : canRead (base + BitVec.ofNat 64 (forkTextBytes isGloas)) 1 = true ∧
      canRead (base + BitVec.ofNat 64 (forkTextBytes isGloas + 1)) 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some i_li0) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i_li0) := by
  subst hoff
  let exp : instruction := .Make_instruction_I (.ITYPE (0#12, zreg, .Regidx 10#5, .ADDI))
  have hlh : lHalf isGloas (if isGloas then 0x4a else 0x0e) = 0x4501#16 := by
    cases isGloas; · exact lh0_0e
    · exact lh1_4a
  refine step_rvc_gpr_exp isGloas m s base _ (by cases isGloas <;> simp [forkTextBytes])
    (by cases isGloas <;> decide) 0x4501#16 hlh (by decide) i_li0 exp (dec_li0 m hboard) 10#5 0#64
    (by simp [executeSupported, executeScalar, exp, sign_extend, Sail.BitVec.signExtend])
    (by
      have hrg := hagree.regs.next (cpuAdvance s 2).pc
      have hexec := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s hrg 0#12 0#5 10#5 .ADDI
      have h0 : s.reg 0#5 = 0#64 := rfl
      have hz : zreg = .Regidx 0#5 := rfl
      dsimp only [exp]; rw [hz]
      simpa [h0] using hexec)
    hagree hboard hwin hba himg himgRead hpad hpc (cpuStep_li0 s)

private theorem step_li4_at {canRead : Addr → Nat → Bool} (isGloas : Bool)
    (m : SailMachine) (s : CPU) (base : Addr) (off : Nat)
    (hoff : off = if isGloas then 0x4e else 0x12)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base (forkTextBytes isGloas + 2)) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < forkTextBytes isGloas, s.mem (base + BitVec.ofNat 64 i) = linkedByte isGloas i)
    (himgRead : ∀ q, Within base.toNat (forkTextBytes isGloas) q → canRead q 1 = true)
    (hpad : canRead (base + BitVec.ofNat 64 (forkTextBytes isGloas)) 1 = true ∧
      canRead (base + BitVec.ofNat 64 (forkTextBytes isGloas + 1)) 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some i_li4) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i_li4) := by
  subst hoff
  let exp : instruction := .Make_instruction_I (.ITYPE (4#12, zreg, .Regidx 10#5, .ADDI))
  have hlh : lHalf isGloas (if isGloas then 0x4e else 0x12) = 0x4511#16 := by
    cases isGloas; · exact lh0_12
    · exact lh1_4e
  refine step_rvc_gpr_exp isGloas m s base _ (by cases isGloas <;> simp [forkTextBytes])
    (by cases isGloas <;> decide) 0x4511#16 hlh (by decide) i_li4 exp (dec_li4 m hboard) 10#5 4#64
    (by simp [executeSupported, executeScalar, exp, sign_extend, Sail.BitVec.signExtend])
    (by
      have hrg := hagree.regs.next (cpuAdvance s 2).pc
      have hexec := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s hrg
        ((4#6 : BitVec 6).signExtend 12) 0#5 10#5 .ADDI
      have h0 : s.reg 0#5 = 0#64 := rfl
      have hz : zreg = .Regidx 0#5 := rfl
      dsimp only [exp]; rw [hz]
      simpa [h0, show ((4#6 : BitVec 6).signExtend 12).signExtend 64 = 4#64 from by decide] using hexec)
    hagree hboard hwin hba himg himgRead hpad hpc (cpuStep_li4 s)

private theorem step_ret_at {canRead : Addr → Nat → Bool} (isGloas : Bool)
    (m : SailMachine) (s : CPU) (base : Addr) (off : Nat)
    (hoff : off ≤ forkTextBytes isGloas - 2) (heven : off % 2 = 0)
    (hlh : lHalf isGloas off = 0x8082#16)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base (forkTextBytes isGloas + 2)) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < forkTextBytes isGloas, s.mem (base + BitVec.ofNat 64 i) = linkedByte isGloas i)
    (himgRead : ∀ q, Within base.toNat (forkTextBytes isGloas) q → canRead q 1 = true)
    (hpad : canRead (base + BitVec.ofNat 64 (forkTextBytes isGloas)) 1 = true ∧
      canRead (base + BitVec.ofNat 64 (forkTextBytes isGloas + 1)) 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hra : (s.reg 1#5).toNat % 2 = 0) :
    ∃ m', stepScalar.run m = .ok (some i_jr) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i_jr) := by
  have hpc_m2 : s.pc.toNat % 2 = 0 := by
    rw [hpc]; exact pc_mod2 isGloas base hba hwin off (by cases isGloas <;> simp [forkTextBytes] at hoff ⊢ <;> omega) heven
  have hwin2 : RAMWindow s.pc 2 := by
    rw [hpc]; exact hwin.offset (k := off) (size := 2) (by cases isGloas <;> simp [forkTextBytes] at hoff ⊢ <;> omega)
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := by
    intro _; rw [hpc]; exact hwin.offset (k := off) (size := 4) (by cases isGloas <;> simp [forkTextBytes] at hoff ⊢ <;> omega)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := by
    intro _; rw [hpc]; exact fetch_map isGloas base himgRead hpad hwin off 2 (by cases isGloas <;> simp [forkTextBytes] at hoff ⊢ <;> omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := by
    intro _; rw [hpc]; exact fetch_map isGloas base himgRead hpad hwin off 4 (by cases isGloas <;> simp [forkTextBytes] at hoff ⊢ <;> omega)
  have hread2 : readValue s.mem s.pc 2 = 0x8082#16 := by
    rw [hpc, img_read2 himg off (by cases isGloas <;> simp [forkTextBytes] at hoff ⊢ <;> omega), hlh]
  have hrvc : isRVC 0x8082#16 = true := by decide
  have hdec := dec_jr m hboard
  let exp : instruction := .Make_instruction_J (.JALR (0#12, .Regidx 1#5, zreg))
  have hz : zreg = .Regidx 0#5 := rfl
  have hret := retire_jump_expanded m s hagree hboard 2 i_jr exp (s.reg 1#5)
    (by simp [executeSupported, executeScalar, exp, zeros])
    (by
      have hbd := hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 2).pc)
      have hrg := hagree.regs.next (cpuAdvance s 2).pc
      have hexec := run_JALR_zero (setNextPC m (cpuAdvance s 2).pc) s hrg hbd 1#5 0#5
        (cpuAdvance s 2).pc (lookup_setNextPC m _) hra
      simpa [exp, hz] using hexec)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  refine ⟨m', stepScalar_rvc m m' s hagree hboard hpc_m2 hwin2 hwin4 hmap2 hmap4
    0x8082#16 hread2 hrvc i_jr hdec hm', hb', ?_⟩
  rw [cpuStep_jr]; exact hag'

private theorem step_cld_delay_at {canRead : Addr → Nat → Bool} (isGloas : Bool)
    (m : SailMachine) (s : CPU) (base : Addr) (off : Nat)
    (hoff : off = if isGloas then 0x3e else 0x00)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base (forkTextBytes isGloas + 2)) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < forkTextBytes isGloas, s.mem (base + BitVec.ofNat 64 i) = linkedByte isGloas i)
    (himgRead : ∀ q, Within base.toNat (forkTextBytes isGloas) q → canRead q 1 = true)
    (hpad : canRead (base + BitVec.ofNat 64 (forkTextBytes isGloas)) 1 = true ∧
      canRead (base + BitVec.ofNat 64 (forkTextBytes isGloas + 1)) 1 = true)
    (hrw : ∀ q, canRead q 1 = true → RAMWindow q 1)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (a : Args) (hfit : Fits (a.config + CONFIG_MIN_VALIDATOR_WITHDRAWABILITY_DELAY) 8)
    (hal : (a.config + CONFIG_MIN_VALIDATOR_WITHDRAWABILITY_DELAY) % 8 = 0)
    (ha0 : s.reg 10#5 = addr a.config)
    (hperm : ∀ j < 8, canRead (addr (a.config + CONFIG_MIN_VALIDATOR_WITHDRAWABILITY_DELAY) + BitVec.ofNat 64 j) 1 = true) :
    ∃ m', stepScalar.run m = .ok (some i_cld_delay) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i_cld_delay) := by
  subst hoff
  have hadd : s.reg 10#5 + (128#12 : BitVec 12).signExtend 64 =
      addr (a.config + CONFIG_MIN_VALIDATOR_WITHDRAWABILITY_DELAY) := by
    rw [ha0, show (128#12 : BitVec 12).signExtend 64 = 128#64 from by decide]
    simpa [CONFIG_MIN_VALIDATOR_WITHDRAWABILITY_DELAY] using
      addr_add_nat a.config 128 (by unfold Fits CONFIG_MIN_VALIDATOR_WITHDRAWABILITY_DELAY at hfit; omega)
  have hwin_d : RAMWindow (s.reg 10#5 + (128#12 : BitVec 12).signExtend 64) 8 := by
    rw [hadd]
    exact ramWindow8_of (by unfold Fits at hfit; simp [addr, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : a.config + CONFIG_MIN_VALIDATOR_WITHDRAWABILITY_DELAY < 2 ^ 64)]; omega) hrw hperm
  have hal_d : (s.reg 10#5 + (128#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [hadd]; simp [addr, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by unfold Fits at hfit; omega : a.config + CONFIG_MIN_VALIDATOR_WITHDRAWABILITY_DELAY < 2 ^ 64), hal]
  have hspan_d : canReadSpan canRead (s.reg 10#5 + (128#12 : BitVec 12).signExtend 64) 8 = true := by
    rw [hadd]; exact canReadSpan_of 8 hperm
  let exp : instruction := .Make_instruction_L (.LOAD (128#12, .Regidx 10#5, .Regidx 12#5, false, 8))
  have hlh : lHalf isGloas (if isGloas then 0x3e else 0x00) = 0x6150#16 := by
    cases isGloas; · exact lh0_00
    · exact lh1_3e
  refine step_rvc_gpr_exp isGloas m s base _ (by cases isGloas <;> simp [forkTextBytes])
    (by cases isGloas <;> decide) 0x6150#16 hlh (by decide) i_cld_delay exp (dec_cld_delay m hboard)
    12#5 (read64Mem s.mem (s.reg 10#5 + 128#64))
    (by
      dsimp only [executeSupported, executeScalar, i_cld_delay, exp]
      simp [creg2reg_idx, zero_extend, Sail.BitVec.zeroExtend])
    (by
      have hbd := hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 2).pc)
      have hrg := hagree.regs.next (cpuAdvance s 2).pc
      have hrm := hagree.ram.of_mem_eq (after := setNextPC m (cpuAdvance s 2).pc) rfl
      have hexec := execute_LOAD8_RAM (setNextPC m (cpuAdvance s 2).pc) s 10#5 12#5 128#12
        hbd hrg hrm hwin_d hal_d hspan_d
      simpa [exp, show (128#12 : BitVec 12).signExtend 64 = 128#64 from by decide] using hexec)
    hagree hboard hwin hba himg himgRead hpad hpc (cpuStep_cld_delay s)

private theorem step_bltu_a3_a2_at {canRead : Addr → Nat → Bool} (isGloas : Bool)
    (m : SailMachine) (s : CPU) (base : Addr) (off : Nat)
    (hoff : off = if isGloas then 0x44 else 0x08)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base (forkTextBytes isGloas + 2)) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < forkTextBytes isGloas, s.mem (base + BitVec.ofNat 64 i) = linkedByte isGloas i)
    (himgRead : ∀ q, Within base.toNat (forkTextBytes isGloas) q → canRead q 1 = true)
    (hpad : canRead (base + BitVec.ofNat 64 (forkTextBytes isGloas)) 1 = true ∧
      canRead (base + BitVec.ofNat 64 (forkTextBytes isGloas + 1)) 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some i_bltu_a3_a2) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i_bltu_a3_a2) := by
  subst hoff
  have lw : lWord isGloas (if isGloas then 0x44 else 0x08) = 0x00c6e563#32 := by
    cases isGloas; · exact lw0_08
    · exact lw1_44
  have hrvc_f : isRVC (lHalf isGloas (if isGloas then 0x44 else 0x08)) = false := by
    cases isGloas <;> decide
  have hpc_m2 : s.pc.toNat % 2 = 0 := by
    rw [hpc]; cases isGloas <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      exact pc_mod2 _ base hba hwin _ (by simp [forkTextBytes]) (by decide)
  refine step_base_branch isGloas m s base _ (by cases isGloas <;> simp [forkTextBytes])
    (by cases isGloas <;> decide) 0x00c6e563#32 lw hrvc_f i_bltu_a3_a2 (dec_bltu_a3_a2 m hboard)
    (decide ((s.reg 13#5).toNat < (s.reg 12#5).toNat)) (s.pc + 10#64)
    (by
      have hbd := (hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 4).pc)).bare
      have hrg := hagree.regs.next (cpuAdvance s 4).pc
      have hhal : Sail.BitVec.access (s.pc + (10#13 : BitVec 13).signExtend 64) 0 = 0#1 := by
        have heven : (10#13 : BitVec 13).signExtend 64 = 10#64 := by decide
        rw [heven]
        change BitVec.ofBool ((s.pc + 10#64).getLsbD 0) = 0#1
        have hm2 : (BitVec.toNat s.pc + 10) % 2 ≠ 1 := by omega
        simp [BitVec.getLsbD, hm2]
      have hexec := exec_BLTU (setNextPC m (cpuAdvance s 4).pc) s hrg hbd 10#13 12#5 13#5 hhal
      have himm10 : (10#13 : BitVec 13).signExtend 64 = 10#64 := by decide
      rw [himm10] at hexec
      by_cases hlt : (s.reg 13#5).toNat < (s.reg 12#5).toNat
      · rw [ite_eq_left (by simp [hlt])]; rw [ite_eq_left hlt] at hexec; exact hexec
      · rw [ite_eq_right (by simp [hlt])]; rw [ite_eq_right hlt] at hexec; exact hexec)
    hagree hboard hwin hba himg himgRead hpad hpc
    (by
      rw [cpuStep_bltu_a3_a2]
      by_cases hlt : (s.reg 13#5).toNat < (s.reg 12#5).toNat
      · simp [hlt]
      · simp [hlt])

/-! ### Full Execution Theorem: Pre-Gloas (`phase0..fulu`) -/

private theorem eval_preGloas (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hpre : a.fork ≠ .gloas)
    (hentry : spec.entry m a)
    (hadm : Contract.Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (hfmatch : ForkMatch e a.fork) :
    ∃ f evs,
      SailWalk e.canRead e.sail e.cpu f.sail f.cpu evs ∧
      Contract.project e f.cpu evs =
        { status := if delayAt m a + churnAt m a / 2 < 2 ^ 64 then Status.OK else Status.INVALID_OVERFLOW
          after := f.cpu.mem
          reads := Contract.dataBytes e false evs
          writes := Contract.dataBytes e true evs
          calls := []
          effects := []
          stack := 0
          steps := if delayAt m a + churnAt m a / 2 < 2 ^ 64 then 8 else 7 } ∧
      (delayAt m a + churnAt m a / 2 < 2 ^ 64 → ∀ p, f.cpu.mem p =
        store64Mem m (addr a.out) (BitVec.ofNat 64 (delayAt m a + churnAt m a / 2)) p) ∧
      (2 ^ 64 ≤ delayAt m a + churnAt m a / 2 → ∀ p, f.cpu.mem p = m p) ∧
      (∀ p, ¬spec.writable m a p → f.cpu.mem p = m p) ∧
      (∀ p ∈ Contract.dataBytes e false evs, spec.readable m a p) ∧
      (∀ p ∈ Contract.dataBytes e true evs, spec.writable m a p) ∧
      Contract.Returned e f ∧
      Contract.dataBytes e false evs =
        (([⟨false, addr (a.config + 128), 8⟩, ⟨false, addr (a.config + 160), 8⟩].flatMap DataAccess.addresses).filter
          fun p => !decide (Contract.stack e p) && !decide (Contract.image e p)) ∧
      Contract.dataBytes e true evs =
        (if delayAt m a + churnAt m a / 2 < 2 ^ 64 then
          ((DataAccess.addresses ⟨true, addr a.out, 8⟩).filter
            fun p => !decide (Contract.stack e p) && !decide (Contract.image e p))
         else []) := by
  obtain ⟨hcfg_al, hcfg_fit, hout_al, hout_fit, _hapart⟩ := hentry
  obtain ⟨v, hv_mem, hv_fk, htb, heoff, hbd, hvw, hpl, himgR, hrw', _hex⟩ := hfmatch
  have hfg : decide (v.imageIdx ≠ 0) = false := by
    rw [variant_imageIdx_eq hv_mem hv_fk]; simp [hpre]
  have hboard0 : ScalarBoard e.sail := hbd ▸ hadm.board
  have hview0 : StateAgrees e.canRead e.sail e.cpu := hvw ▸ hadm.view
  obtain ⟨hwin, hba, himg_s0, hpad⟩ :
      RAMWindow e.base (forkTextBytes false + 2) ∧ e.base.toNat % 4 = 0 ∧
      (∀ i < forkTextBytes false, e.cpu.mem (e.base + BitVec.ofNat 64 i) = linkedByte false i) ∧
      (e.canRead (e.base + BitVec.ofNat 64 (forkTextBytes false)) 1 = true ∧
       e.canRead (e.base + BitVec.ofNat 64 (forkTextBytes false + 1)) 1 = true) := by
    rw [hfg] at hpl; exact hpl ▸ hadm.placed
  have himgR' : ∀ p, Within e.base.toNat (forkTextBytes false) p → e.canRead p 1 = true := by
    intro p hp; rw [hfg] at himgR; exact (himgR ▸ hadm.imageRead) p hp
  have hpc0 : e.cpu.pc = e.base + BitVec.ofNat 64 0 := by simpa [heoff] using hadm.pc
  have ha0 : e.cpu.reg 10#5 = addr a.config := by
    simpa [argsList, addr, Lantern.Reference.addr] using hadm.argRegs 0 (by simp [argsList])
  have ha1 : e.cpu.reg 11#5 = addr a.out := by
    simpa [argsList, addr, Lantern.Reference.addr] using hadm.argRegs 1 (by simp [argsList])
  have hmem0 : ∀ p, e.cpu.mem p = m p := hadm.memory
  have hdel_fit : Fits (a.config + CONFIG_MIN_VALIDATOR_WITHDRAWABILITY_DELAY) 8 := by
    unfold Fits CONFIG_SIZE at hcfg_fit; unfold Fits CONFIG_MIN_VALIDATOR_WITHDRAWABILITY_DELAY; omega
  have hdel_al : (a.config + CONFIG_MIN_VALIDATOR_WITHDRAWABILITY_DELAY) % 8 = 0 := by
    unfold CONFIG_MIN_VALIDATOR_WITHDRAWABILITY_DELAY; omega
  have hch_fit : Fits (a.config + CONFIG_CHURN_LIMIT_QUOTIENT) 8 := by
    unfold Fits CONFIG_SIZE at hcfg_fit; unfold Fits CONFIG_CHURN_LIMIT_QUOTIENT; omega
  have hch_al : (a.config + CONFIG_CHURN_LIMIT_QUOTIENT) % 8 = 0 := by
    unfold CONFIG_CHURN_LIMIT_QUOTIENT; omega
  have hdel_perm : ∀ j < 8,
      e.canRead (addr (a.config + CONFIG_MIN_VALIDATOR_WITHDRAWABILITY_DELAY) + BitVec.ofNat 64 j) 1 = true := by
    intro j hj; apply hadm.readPerm
    change Within a.config CONFIG_SIZE (addr (a.config + CONFIG_MIN_VALIDATOR_WITHDRAWABILITY_DELAY) + BitVec.ofNat 64 j)
    rw [addr_add_nat _ j (by unfold Fits at hdel_fit; omega)]
    dsimp only [Within, addr, Lantern.Reference.addr]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hdel_fit; omega)]
    unfold CONFIG_MIN_VALIDATOR_WITHDRAWABILITY_DELAY CONFIG_SIZE; omega
  have hch_perm : ∀ j < 8,
      e.canRead (addr (a.config + CONFIG_CHURN_LIMIT_QUOTIENT) + BitVec.ofNat 64 j) 1 = true := by
    intro j hj; apply hadm.readPerm
    change Within a.config CONFIG_SIZE (addr (a.config + CONFIG_CHURN_LIMIT_QUOTIENT) + BitVec.ofNat 64 j)
    rw [addr_add_nat _ j (by unfold Fits at hch_fit; omega)]
    dsimp only [Within, addr, Lantern.Reference.addr]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hch_fit; omega)]
    unfold CONFIG_CHURN_LIMIT_QUOTIENT CONFIG_SIZE; omega
  have hout_perm : ∀ j < 8, e.canRead (addr a.out + BitVec.ofNat 64 j) 1 = true := by
    intro j hj; refine (hadm.writePerm _ ?_).1
    dsimp only [spec, ComputeMinEpochsForBlockRequests.spec, writable]
    change Within a.out 8 (addr a.out + BitVec.ofNat 64 j)
    rw [addr_add_nat _ j (by unfold Fits at hout_fit; omega)]
    dsimp only [Within, addr, Lantern.Reference.addr]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hout_fit; omega)]; omega
  have hm_eq : e.cpu.mem = m := funext hmem0
  -- Step 0 (0x00): c.ld a2, 0x80(a0)
  obtain ⟨m1, hm1, hb1, hag1⟩ := step_cld_delay_at false e.sail e.cpu e.base 0 rfl
    hview0 hboard0 hwin hba himg_s0 himgR' hpad hrw' hpc0 a hdel_fit hdel_al ha0 hdel_perm
  obtain ⟨s1, hs1_eq⟩ : ∃ s1 : CPU, s1 = cpuStep e.cpu i_cld_delay := ⟨_, rfl⟩
  rw [← hs1_eq] at hag1
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 2 := by
    rw [hs1_eq, cpuStep_cld_delay, cpuPut_pc, cpuAdvance_pc, hpc0, BitVec.add_assoc]; rfl
  have hs1_mem : s1.mem = e.cpu.mem := by rw [hs1_eq, cpuStep_cld_delay, cpuPut_mem, cpuAdvance_mem]
  have hs1_a0 : s1.reg 10#5 = addr a.config := by rw [hs1_eq, cpuStep_cld_delay, cpuPut_reg]; simp [ha0]
  have hs1_a1 : s1.reg 11#5 = addr a.out := by rw [hs1_eq, cpuStep_cld_delay, cpuPut_reg]; simp [ha1]
  have hs1_a2 : s1.reg 12#5 = BitVec.ofNat 64 (delayAt m a) := by
    rw [hs1_eq, cpuStep_cld_delay, cpuPut_reg]
    simp [ha0, hm_eq, addr_add_nat a.config 128 (by unfold Fits CONFIG_MIN_VALIDATOR_WITHDRAWABILITY_DELAY at hdel_fit; omega)]
    rw [show CONFIG_MIN_VALIDATOR_WITHDRAWABILITY_DELAY = 128 from rfl] at hdel_fit
    rw [read64Mem_eq_ofNat_u64At m _ hdel_fit]; rfl
  have hs1_ra : s1.reg 1#5 = e.cpu.reg 1#5 := by rw [hs1_eq, cpuStep_cld_delay, cpuPut_reg]; simp
  have hs1_sp : s1.reg 2#5 = e.cpu.reg 2#5 := by rw [hs1_eq, cpuStep_cld_delay, cpuPut_reg]; simp
  have hs1_pres : ∀ r ∈ lp64dPreservedRegs, s1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; rw [hs1_eq, cpuStep_cld_delay, cpuPut_reg]
    have hne : BitVec.ofNat 5 r ≠ 12#5 := by
      simp [lp64dPreservedRegs] at hr; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have hne0 : BitVec.ofNat 5 r ≠ 0#5 := by
      simp [lp64dPreservedRegs] at hr; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    simp [hne, hne0]
  -- Step 1 (0x02): c.ld a3, 0xa0(a0)
  obtain ⟨m2, hm2, hb2, hag2⟩ := by
    have hadd : s1.reg 10#5 + (160#12 : BitVec 12).signExtend 64 =
        addr (a.config + CONFIG_CHURN_LIMIT_QUOTIENT) := by
      rw [hs1_a0, show (160#12 : BitVec 12).signExtend 64 = 160#64 from by decide]
      simpa [CONFIG_CHURN_LIMIT_QUOTIENT] using
        addr_add_nat a.config 160 (by unfold Fits CONFIG_CHURN_LIMIT_QUOTIENT at hch_fit; omega)
    have hwin_c : RAMWindow (s1.reg 10#5 + (160#12 : BitVec 12).signExtend 64) 8 := by
      rw [hadd]
      exact ramWindow8_of (by unfold Fits at hch_fit; simp [addr, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : a.config + CONFIG_CHURN_LIMIT_QUOTIENT < 2 ^ 64)]; omega) hrw' hch_perm
    have hal_c : (s1.reg 10#5 + (160#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
      rw [hadd]; simp [addr, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by unfold Fits at hch_fit; omega : a.config + CONFIG_CHURN_LIMIT_QUOTIENT < 2 ^ 64), hch_al]
    have hspan_c : canReadSpan e.canRead (s1.reg 10#5 + (160#12 : BitVec 12).signExtend 64) 8 = true := by
      rw [hadd]; exact canReadSpan_of 8 hch_perm
    let exp : instruction := .Make_instruction_L (.LOAD (160#12, .Regidx 10#5, .Regidx 13#5, false, 8))
    exact step_rvc_gpr_exp false m1 s1 e.base 2 (by simp [forkTextBytes]) (by decide)
      0x7154#16 lh0_02 (by decide) i_cld_churn exp (dec_cld_churn m1 hb1)
      13#5 (read64Mem s1.mem (s1.reg 10#5 + 160#64))
      (by
        dsimp only [executeSupported, executeScalar, i_cld_churn, exp]
        simp [creg2reg_idx, zero_extend, Sail.BitVec.zeroExtend])
      (by
        have hbd := hb1.of_system (SystemRegistersAgree.setNextPC m1 (cpuAdvance s1 2).pc)
        have hrg := hag1.regs.next (cpuAdvance s1 2).pc
        have hrm := hag1.ram.of_mem_eq (after := setNextPC m1 (cpuAdvance s1 2).pc) rfl
        have hexec := execute_LOAD8_RAM (setNextPC m1 (cpuAdvance s1 2).pc) s1 10#5 13#5 160#12
          hbd hrg hrm hwin_c hal_c hspan_c
        simpa [exp, show (160#12 : BitVec 12).signExtend 64 = 160#64 from by decide] using hexec)
      hag1 hb1 hwin hba (hs1_mem ▸ himg_s0) himgR' hpad hs1_pc (cpuStep_cld_churn s1)
  obtain ⟨s2, hs2_eq⟩ : ∃ s2 : CPU, s2 = cpuStep s1 i_cld_churn := ⟨_, rfl⟩
  rw [← hs2_eq] at hag2
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 4 := by
    rw [hs2_eq, cpuStep_cld_churn, cpuPut_pc, cpuAdvance_pc, hs1_pc, BitVec.add_assoc]; rfl
  have hs2_mem : s2.mem = e.cpu.mem := by rw [hs2_eq, cpuStep_cld_churn, cpuPut_mem, cpuAdvance_mem, hs1_mem]
  have hs2_a1 : s2.reg 11#5 = addr a.out := by rw [hs2_eq, cpuStep_cld_churn, cpuPut_reg]; simp [hs1_a1]
  have hs2_a2 : s2.reg 12#5 = BitVec.ofNat 64 (delayAt m a) := by rw [hs2_eq, cpuStep_cld_churn, cpuPut_reg]; simp [hs1_a2]
  have hs2_a3 : s2.reg 13#5 = BitVec.ofNat 64 (churnAt m a) := by
    rw [hs2_eq, cpuStep_cld_churn, cpuPut_reg]
    simp only [hs1_a0, hs1_mem, hm_eq]
    rw [show addr a.config + 160#64 = addr (a.config + CONFIG_CHURN_LIMIT_QUOTIENT) from by
      simpa [CONFIG_CHURN_LIMIT_QUOTIENT] using
        addr_add_nat a.config 160 (by unfold Fits CONFIG_CHURN_LIMIT_QUOTIENT at hch_fit; omega)]
    rw [read64Mem_eq_ofNat_u64At m _ hch_fit]; rfl
  have hs2_ra : s2.reg 1#5 = e.cpu.reg 1#5 := by rw [hs2_eq, cpuStep_cld_churn, cpuPut_reg]; simp [hs1_ra]
  have hs2_sp : s2.reg 2#5 = e.cpu.reg 2#5 := by rw [hs2_eq, cpuStep_cld_churn, cpuPut_reg]; simp [hs1_sp]
  have hs2_pres : ∀ r ∈ lp64dPreservedRegs, s2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; rw [hs2_eq, cpuStep_cld_churn, cpuPut_reg]
    have hne : BitVec.ofNat 5 r ≠ 13#5 := by
      simp [lp64dPreservedRegs] at hr; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have hne0 : BitVec.ofNat 5 r ≠ 0#5 := by
      simp [lp64dPreservedRegs] at hr; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    simp [hne, hne0, hs1_pres r hr]
  -- Step 2 (0x04): c.srli a3, 1
  obtain ⟨m3, hm3, hb3, hag3⟩ := by
    let exp : instruction := .Make_instruction_S (.SHIFTIOP (1#6, .Regidx 13#5, .Regidx 13#5, .SRLI))
    exact step_rvc_gpr_exp false m2 s2 e.base 4 (by simp [forkTextBytes]) (by decide)
      0x8285#16 lh0_04 (by decide) i_csrli exp (dec_csrli m2 hb2)
      13#5 (s2.reg 13#5 >>> 1)
      (by dsimp only [executeSupported, executeScalar, i_csrli, exp]; simp [creg2reg_idx]; decide)
      (by simpa [exp] using exec_SHIFTIOP (setNextPC m2 (cpuAdvance s2 2).pc) s2 (hag2.regs.next _) 1#6 13#5 13#5 .SRLI)
      hag2 hb2 hwin hba (hs2_mem ▸ himg_s0) himgR' hpad hs2_pc (cpuStep_csrli s2)
  obtain ⟨s3, hs3_eq⟩ : ∃ s3 : CPU, s3 = cpuStep s2 i_csrli := ⟨_, rfl⟩
  rw [← hs3_eq] at hag3
  have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 6 := by
    rw [hs3_eq, cpuStep_csrli, cpuPut_pc, cpuAdvance_pc, hs2_pc, BitVec.add_assoc]; rfl
  have hs3_mem : s3.mem = e.cpu.mem := by rw [hs3_eq, cpuStep_csrli, cpuPut_mem, cpuAdvance_mem, hs2_mem]
  have hs3_a1 : s3.reg 11#5 = addr a.out := by rw [hs3_eq, cpuStep_csrli, cpuPut_reg]; simp [hs2_a1]
  have hs3_a2 : s3.reg 12#5 = BitVec.ofNat 64 (delayAt m a) := by rw [hs3_eq, cpuStep_csrli, cpuPut_reg]; simp [hs2_a2]
  have hs3_a3 : s3.reg 13#5 = BitVec.ofNat 64 (churnAt m a / 2) := by
    rw [hs3_eq, cpuStep_csrli, cpuPut_reg]; simp [hs2_a3]; dsimp only [churnAt]; exact shr1_eq_div2 _ (SailData.Mem.u64At_lt m _)
  have hs3_ra : s3.reg 1#5 = e.cpu.reg 1#5 := by rw [hs3_eq, cpuStep_csrli, cpuPut_reg]; simp [hs2_ra]
  have hs3_sp : s3.reg 2#5 = e.cpu.reg 2#5 := by rw [hs3_eq, cpuStep_csrli, cpuPut_reg]; simp [hs2_sp]
  have hs3_pres : ∀ r ∈ lp64dPreservedRegs, s3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; rw [hs3_eq, cpuStep_csrli, cpuPut_reg]
    have hne : BitVec.ofNat 5 r ≠ 13#5 := by
      simp [lp64dPreservedRegs] at hr; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have hne0 : BitVec.ofNat 5 r ≠ 0#5 := by
      simp [lp64dPreservedRegs] at hr; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    simp [hne, hne0, hs2_pres r hr]
  -- Step 3 (0x06): c.add a3, a2
  obtain ⟨m4, hm4, hb4, hag4⟩ := by
    let exp : instruction := .Make_instruction_R (.RTYPE (.Regidx 12#5, .Regidx 13#5, .Regidx 13#5, .ADD))
    exact step_rvc_gpr_exp false m3 s3 e.base 6 (by simp [forkTextBytes]) (by decide)
      0x96b2#16 lh0_06 (by decide) i_cadd exp (dec_cadd m3 hb3)
      13#5 (s3.reg 13#5 + s3.reg 12#5)
      (by rfl)
      (by simpa [exp] using exec_RTYPE (setNextPC m3 (cpuAdvance s3 2).pc) s3 (hag3.regs.next _) 12#5 13#5 13#5 .ADD)
      hag3 hb3 hwin hba (hs3_mem ▸ himg_s0) himgR' hpad hs3_pc (cpuStep_cadd s3)
  obtain ⟨s4, hs4_eq⟩ : ∃ s4 : CPU, s4 = cpuStep s3 i_cadd := ⟨_, rfl⟩
  rw [← hs4_eq] at hag4
  have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 8 := by
    rw [hs4_eq, cpuStep_cadd, cpuPut_pc, cpuAdvance_pc, hs3_pc, BitVec.add_assoc]; rfl
  have hs4_mem : s4.mem = e.cpu.mem := by rw [hs4_eq, cpuStep_cadd, cpuPut_mem, cpuAdvance_mem, hs3_mem]
  have hs4_a1 : s4.reg 11#5 = addr a.out := by rw [hs4_eq, cpuStep_cadd, cpuPut_reg]; simp [hs3_a1]
  have hs4_a2 : s4.reg 12#5 = BitVec.ofNat 64 (delayAt m a) := by rw [hs4_eq, cpuStep_cadd, cpuPut_reg]; simp [hs3_a2]
  have hs4_a3 : s4.reg 13#5 = BitVec.ofNat 64 (churnAt m a / 2) + BitVec.ofNat 64 (delayAt m a) := by
    rw [hs4_eq, cpuStep_cadd, cpuPut_reg]; simp [hs3_a3, hs3_a2]
  have hs4_ra : s4.reg 1#5 = e.cpu.reg 1#5 := by rw [hs4_eq, cpuStep_cadd, cpuPut_reg]; simp [hs3_ra]
  have hs4_sp : s4.reg 2#5 = e.cpu.reg 2#5 := by rw [hs4_eq, cpuStep_cadd, cpuPut_reg]; simp [hs3_sp]
  have hs4_pres : ∀ r ∈ lp64dPreservedRegs, s4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; rw [hs4_eq, cpuStep_cadd, cpuPut_reg]
    have hne : BitVec.ofNat 5 r ≠ 13#5 := by
      simp [lp64dPreservedRegs] at hr; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have hne0 : BitVec.ofNat 5 r ≠ 0#5 := by
      simp [lp64dPreservedRegs] at hr; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    simp [hne, hne0, hs3_pres r hr]
  -- Step 4 (0x08): bltu a3, a2, +10
  obtain ⟨m5, hm5, hb5, hag5⟩ := step_bltu_a3_a2_at false m4 s4 e.base 8 rfl
    hag4 hb4 hwin hba (hs4_mem ▸ himg_s0) himgR' hpad hs4_pc
  obtain ⟨s5, hs5_eq⟩ : ∃ s5 : CPU, s5 = cpuStep s4 i_bltu_a3_a2 := ⟨_, rfl⟩
  rw [← hs5_eq] at hag5
  have hdel_lt : delayAt m a < 2 ^ 64 := SailData.Mem.u64At_lt m _
  have hch2_lt : churnAt m a / 2 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (SailData.Mem.u64At_lt m _)
  have hbr_iff : (s4.reg 13#5).toNat < (s4.reg 12#5).toNat ↔ 2 ^ 64 ≤ delayAt m a + churnAt m a / 2 := by
    rw [hs4_a3, hs4_a2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdel_lt]
    exact add_wrap_lt_iff_r (delayAt m a) (churnAt m a / 2) hdel_lt hch2_lt
  by_cases hsum : delayAt m a + churnAt m a / 2 < 2 ^ 64
  · have hnot : ¬ ((s4.reg 13#5).toNat < (s4.reg 12#5).toNat) := by rw [hbr_iff]; omega
    have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 0x0c := by
      rw [hs5_eq, cpuStep_bltu_a3_a2]; rw [ite_eq_right hnot, cpuAdvance_pc, hs4_pc, BitVec.add_assoc]; rfl
    have hs5_mem : s5.mem = e.cpu.mem := by
      rw [hs5_eq, cpuStep_bltu_a3_a2]; rw [ite_eq_right hnot, cpuAdvance_mem, hs4_mem]
    have hs5_a1 : s5.reg 11#5 = addr a.out := by
      rw [hs5_eq, cpuStep_bltu_a3_a2]; rw [ite_eq_right hnot]; exact hs4_a1
    have hs5_a3 : s5.reg 13#5 = BitVec.ofNat 64 (delayAt m a + churnAt m a / 2) := by
      rw [hs5_eq, cpuStep_bltu_a3_a2, ite_eq_right hnot]
      change s4.reg 13#5 = _
      rw [hs4_a3, BitVec.add_comm]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hdel_lt, Nat.mod_eq_of_lt hch2_lt, Nat.mod_eq_of_lt hsum]
    have hs5_ra : s5.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs5_eq, cpuStep_bltu_a3_a2]; rw [ite_eq_right hnot]; exact hs4_ra
    have hs5_sp : s5.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs5_eq, cpuStep_bltu_a3_a2]; rw [ite_eq_right hnot]; exact hs4_sp
    have hs5_pres : ∀ r ∈ lp64dPreservedRegs, s5.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs5_eq, cpuStep_bltu_a3_a2]; rw [ite_eq_right hnot]; exact hs4_pres r hr
    -- Step 5 (0x0c): c.sd a3, 0(a1)
    obtain ⟨m6, hm6, hb6, hag6⟩ := step_csd_at false m5 s5 e.base 0x0c rfl
      hag5 hb5 hwin hba (hs5_mem ▸ himg_s0) himgR' hpad hrw' hs5_pc a hout_fit hout_al hs5_a1 hout_perm
    obtain ⟨s6, hs6_eq⟩ : ∃ s6 : CPU, s6 = cpuStep s5 i_csd := ⟨_, rfl⟩
    rw [← hs6_eq] at hag6
    have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 0x0e := by
      rw [hs6_eq, cpuStep_csd, cpuAdvance_pc, hs5_pc, BitVec.add_assoc]; rfl
    have hs6_mem : ∀ p, s6.mem p = store64Mem m (addr a.out) (BitVec.ofNat 64 (delayAt m a + churnAt m a / 2)) p := by
      intro p; rw [hs6_eq, cpuStep_csd]; dsimp only [cpuAdvance]
      rw [hs5_a1, hs5_a3, show s5.mem = m from funext fun q => (hs5_mem ▸ hmem0 q)]
    have hs6_img : ∀ i < forkTextBytes false, s6.mem (e.base + BitVec.ofNat 64 i) = linkedByte false i := by
      intro i hi; rw [hs6_mem]
      have hnw : ¬spec.writable m a (e.base + BitVec.ofNat 64 i) := by
        intro hw
        apply hadm.dataApart (e.base + BitVec.ofNat 64 i) hw
        change Contract.image e (e.base + BitVec.ofNat 64 i)
        unfold Contract.image Within
        have hno := hwin.noWrap
        have hnat : (e.base + BitVec.ofNat 64 i).toNat = e.base.toNat + i := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by simp [forkTextBytes] at hi; omega : i < 2 ^ 64),
            Nat.mod_eq_of_lt (by simp [forkTextBytes] at hno hi; omega : e.base.toNat + i < 2 ^ 64)]
        rw [hnat, htb, hfg]; exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hi _⟩
      rw [store64Mem_outside m a.out _ hout_fit _ hnw, ← hmem0]; exact himg_s0 i hi
    have hs6_ra : s6.reg 1#5 = e.cpu.reg 1#5 := by rw [hs6_eq, cpuStep_csd_reg, hs5_ra]
    have hs6_sp : s6.reg 2#5 = e.cpu.reg 2#5 := by rw [hs6_eq, cpuStep_csd_reg, hs5_sp]
    have hs6_pres : ∀ r ∈ lp64dPreservedRegs, s6.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs6_eq, cpuStep_csd_reg]; exact hs5_pres r hr
    -- Step 6 (0x0e): c.li a0, 0
    obtain ⟨m7, hm7, hb7, hag7⟩ := step_li0_at false m6 s6 e.base 0x0e rfl
      hag6 hb6 hwin hba hs6_img himgR' hpad hs6_pc
    obtain ⟨s7, hs7_eq⟩ : ∃ s7 : CPU, s7 = cpuStep s6 i_li0 := ⟨_, rfl⟩
    rw [← hs7_eq] at hag7
    have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 0x10 := by
      rw [hs7_eq, cpuStep_li0, cpuPut_pc, cpuAdvance_pc, hs6_pc, BitVec.add_assoc]; rfl
    have hs7_mem : s7.mem = s6.mem := by rw [hs7_eq, cpuStep_li0, cpuPut_mem, cpuAdvance_mem]
    have hs7_a0 : s7.reg 10#5 = 0#64 := by rw [hs7_eq, cpuStep_li0, cpuPut_reg]; rfl
    have hs7_ra : s7.reg 1#5 = e.cpu.reg 1#5 := by rw [hs7_eq, cpuStep_li0, cpuPut_reg]; simp [hs6_ra]
    have hs7_sp : s7.reg 2#5 = e.cpu.reg 2#5 := by rw [hs7_eq, cpuStep_li0, cpuPut_reg]; simp [hs6_sp]
    have hs7_pres : ∀ r ∈ lp64dPreservedRegs, s7.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs7_eq, cpuStep_li0, cpuPut_reg]
      have hne : BitVec.ofNat 5 r ≠ 10#5 := by
        simp [lp64dPreservedRegs] at hr; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      have hne0 : BitVec.ofNat 5 r ≠ 0#5 := by
        simp [lp64dPreservedRegs] at hr; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      simp [hne, hne0, hs6_pres r hr]
    have hs7_img : ∀ i < forkTextBytes false, s7.mem (e.base + BitVec.ofNat 64 i) = linkedByte false i := by
      intro i hi; rw [hs7_mem]; exact hs6_img i hi
    -- Step 7 (0x10): c.jr ra
    obtain ⟨m8, hm8, hb8, hag8⟩ := step_ret_at false m7 s7 e.base 0x10 (by simp [forkTextBytes]) (by decide)
      lh0_10 hag7 hb7 hwin hba hs7_img himgR' hpad hs7_pc (hs7_ra ▸ hadm.raEven)
    obtain ⟨f, hf_eq⟩ : ∃ f : CPU, f = cpuStep s7 i_jr := ⟨_, rfl⟩
    rw [← hf_eq] at hag8
    let evs : List Event :=
      [⟨e.cpu.pc, e.cpu.reg 2#5, dataAccessesAt e.cpu i_cld_delay, none⟩,
       ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 i_cld_churn, none⟩,
       ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 i_csrli, none⟩,
       ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 i_cadd, none⟩,
       ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 i_bltu_a3_a2, none⟩,
       ⟨s5.pc, s5.reg 2#5, dataAccessesAt s5 i_csd, none⟩,
       ⟨s6.pc, s6.reg 2#5, dataAccessesAt s6 i_li0, none⟩,
       ⟨s7.pc, s7.reg 2#5, dataAccessesAt s7 i_jr, none⟩]
    have hwalk : SailWalk e.canRead e.sail e.cpu m8 f evs :=
      .step rfl hm1 hs1_eq hag1
        (.step rfl hm2 hs2_eq hag2
          (.step rfl hm3 hs3_eq hag3
            (.step rfl hm4 hs4_eq hag4
              (.step rfl hm5 hs5_eq hag5
                (.step rfl hm6 hs6_eq hag6
                  (.step rfl hm7 hs7_eq hag7
                    (.last rfl hm8 hf_eq hag8)))))))
    have hf_mem : ∀ p, f.mem p = store64Mem m (addr a.out) (BitVec.ofNat 64 (delayAt m a + churnAt m a / 2)) p := by
      intro p; rw [hf_eq, cpuStep_jr, hs7_mem, hs6_mem]
    have hreads_in : ∀ p ∈ Contract.dataBytes e false evs, spec.readable m a p := by
      intro p hp
      simp [Contract.dataBytes, evs, dataAccessesAt, DataAccess.addresses] at hp
      rcases hp with ⟨⟨j, hj, rfl⟩, _⟩ | ⟨⟨j, hj, rfl⟩, _⟩
      · rw [ha0, show (128#64 : Addr) = BitVec.ofNat 64 128 from rfl,
          addr_add_nat a.config 128 (by unfold Fits CONFIG_MIN_VALIDATOR_WITHDRAWABILITY_DELAY at hdel_fit; omega),
          addr_add_nat (a.config + 128) j (by unfold Fits CONFIG_MIN_VALIDATOR_WITHDRAWABILITY_DELAY at hdel_fit; omega)]
        change Within a.config CONFIG_SIZE (addr (a.config + 128 + j))
        dsimp only [Within, addr, Lantern.Reference.addr]
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits CONFIG_MIN_VALIDATOR_WITHDRAWABILITY_DELAY at hdel_fit; omega)]
        unfold CONFIG_SIZE; omega
      · rw [hs1_a0, show (160#64 : Addr) = BitVec.ofNat 64 160 from rfl,
          addr_add_nat a.config 160 (by unfold Fits CONFIG_CHURN_LIMIT_QUOTIENT at hch_fit; omega),
          addr_add_nat (a.config + 160) j (by unfold Fits CONFIG_CHURN_LIMIT_QUOTIENT at hch_fit; omega)]
        change Within a.config CONFIG_SIZE (addr (a.config + 160 + j))
        dsimp only [Within, addr, Lantern.Reference.addr]
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits CONFIG_CHURN_LIMIT_QUOTIENT at hch_fit; omega)]
        unfold CONFIG_SIZE; omega
    have hwrites_in : ∀ p ∈ Contract.dataBytes e true evs, spec.writable m a p := by
      intro p hp
      simp only [Contract.dataBytes, evs, dataAccessesAt, List.flatMap,
        List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hp
      rcases (by simpa [DataAccess.addresses] using hp.1 : ∃ j < 8, s5.reg 11#5 + BitVec.ofNat 64 j = p) with ⟨j, hj, rfl⟩
      rw [hs5_a1, addr_add_nat a.out j (by unfold Fits at hout_fit; omega)]
      change Within a.out 8 (addr (a.out + j))
      dsimp only [Within, addr, Lantern.Reference.addr]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hout_fit; omega)]; omega
    have hunch : ∀ p, ¬spec.writable m a p → f.mem p = m p := fun p hnw =>
      (hf_mem p).trans (store64Mem_outside m a.out _ hout_fit p hnw)
    have hstatus : (f.reg 10).toNat = Status.OK := by
      rw [hf_eq, cpuStep_jr]; change (s7.reg 10#5).toNat = 0; rw [hs7_a0]; rfl
    have hcalls : Contract.calls e evs = [] := by simp [Contract.calls, evs]
    have hstk : Contract.stackUse e evs = 0 := by
      simp [Contract.stackUse, evs, hs1_sp, hs2_sp, hs3_sp, hs4_sp, hs5_sp, hs6_sp, hs7_sp]
      have hlt := (e.cpu.reg 2#5).isLt; omega
    have hproj : Contract.project e f evs =
        { status := Status.OK
          after := f.mem
          reads := Contract.dataBytes e false evs
          writes := Contract.dataBytes e true evs
          calls := []
          effects := []
          stack := 0
          steps := 8 } := by
      dsimp only [Contract.project]; rw [hstatus, hcalls, hstk]; rfl
    have hret : Contract.Returned e ⟨m8, f⟩ :=
      ⟨by rw [hf_eq, cpuStep_jr]; exact hs7_ra,
       fun r hr => by rw [hf_eq, cpuStep_jr]; exact hs7_pres r hr⟩
    have hreads_eq : Contract.dataBytes e false evs =
        (([⟨false, addr (a.config + 128), 8⟩, ⟨false, addr (a.config + 160), 8⟩].flatMap DataAccess.addresses).filter
          fun p => !decide (Contract.stack e p) && !decide (Contract.image e p)) := by
      simp only [Contract.dataBytes, evs, dataAccessesAt, List.flatMap]
      rw [ha0, hs1_a0, addr_add_nat a.config 128 (by unfold Fits CONFIG_MIN_VALIDATOR_WITHDRAWABILITY_DELAY at hdel_fit; omega),
        addr_add_nat a.config 160 (by unfold Fits CONFIG_CHURN_LIMIT_QUOTIENT at hch_fit; omega)]; rfl
    have hwrites_eq : Contract.dataBytes e true evs =
        (if delayAt m a + churnAt m a / 2 < 2 ^ 64 then
          ((DataAccess.addresses ⟨true, addr a.out, 8⟩).filter
            fun p => !decide (Contract.stack e p) && !decide (Contract.image e p))
         else []) := by
      simp [hsum, Contract.dataBytes, evs, dataAccessesAt, hs5_a1]
    exact ⟨⟨m8, f⟩, evs, hwalk, by simp [hsum, hproj], fun _ => hf_mem, fun h => by omega,
      hunch, hreads_in, hwrites_in, hret, hreads_eq, hwrites_eq⟩
  · have hge : 2 ^ 64 ≤ delayAt m a + churnAt m a / 2 := by omega
    have htak : (s4.reg 13#5).toNat < (s4.reg 12#5).toNat := hbr_iff.mpr hge
    have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 0x12 := by
      rw [hs5_eq, cpuStep_bltu_a3_a2]; rw [ite_eq_left htak, hs4_pc, BitVec.add_assoc]; rfl
    have hs5_mem : s5.mem = e.cpu.mem := by
      rw [hs5_eq, cpuStep_bltu_a3_a2]; rw [ite_eq_left htak]; exact hs4_mem
    have hs5_ra : s5.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs5_eq, cpuStep_bltu_a3_a2]; rw [ite_eq_left htak]; exact hs4_ra
    have hs5_sp : s5.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs5_eq, cpuStep_bltu_a3_a2]; rw [ite_eq_left htak]; exact hs4_sp
    have hs5_pres : ∀ r ∈ lp64dPreservedRegs, s5.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs5_eq, cpuStep_bltu_a3_a2]; rw [ite_eq_left htak]; exact hs4_pres r hr
    -- Step 5 (0x12): c.li a0, 4
    obtain ⟨m6, hm6, hb6, hag6⟩ := step_li4_at false m5 s5 e.base 0x12 rfl
      hag5 hb5 hwin hba (hs5_mem ▸ himg_s0) himgR' hpad hs5_pc
    obtain ⟨s6, hs6_eq⟩ : ∃ s6 : CPU, s6 = cpuStep s5 i_li4 := ⟨_, rfl⟩
    rw [← hs6_eq] at hag6
    have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 0x14 := by
      rw [hs6_eq, cpuStep_li4, cpuPut_pc, cpuAdvance_pc, hs5_pc, BitVec.add_assoc]; rfl
    have hs6_mem : s6.mem = e.cpu.mem := by rw [hs6_eq, cpuStep_li4, cpuPut_mem, cpuAdvance_mem, hs5_mem]
    have hs6_a0 : s6.reg 10#5 = 4#64 := by rw [hs6_eq, cpuStep_li4, cpuPut_reg]; rfl
    have hs6_ra : s6.reg 1#5 = e.cpu.reg 1#5 := by rw [hs6_eq, cpuStep_li4, cpuPut_reg]; simp [hs5_ra]
    have hs6_sp : s6.reg 2#5 = e.cpu.reg 2#5 := by rw [hs6_eq, cpuStep_li4, cpuPut_reg]; simp [hs5_sp]
    have hs6_pres : ∀ r ∈ lp64dPreservedRegs, s6.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs6_eq, cpuStep_li4, cpuPut_reg]
      have hne : BitVec.ofNat 5 r ≠ 10#5 := by
        simp [lp64dPreservedRegs] at hr; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      have hne0 : BitVec.ofNat 5 r ≠ 0#5 := by
        simp [lp64dPreservedRegs] at hr; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      simp [hne, hne0, hs5_pres r hr]
    -- Step 6 (0x14): c.jr ra
    obtain ⟨m7, hm7, hb7, hag7⟩ := step_ret_at false m6 s6 e.base 0x14 (by simp [forkTextBytes]) (by decide)
      lh0_14 hag6 hb6 hwin hba (hs6_mem ▸ himg_s0) himgR' hpad hs6_pc (hs6_ra ▸ hadm.raEven)
    obtain ⟨f, hf_eq⟩ : ∃ f : CPU, f = cpuStep s6 i_jr := ⟨_, rfl⟩
    rw [← hf_eq] at hag7
    let evs : List Event :=
      [⟨e.cpu.pc, e.cpu.reg 2#5, dataAccessesAt e.cpu i_cld_delay, none⟩,
       ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 i_cld_churn, none⟩,
       ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 i_csrli, none⟩,
       ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 i_cadd, none⟩,
       ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 i_bltu_a3_a2, none⟩,
       ⟨s5.pc, s5.reg 2#5, dataAccessesAt s5 i_li4, none⟩,
       ⟨s6.pc, s6.reg 2#5, dataAccessesAt s6 i_jr, none⟩]
    have hwalk : SailWalk e.canRead e.sail e.cpu m7 f evs :=
      .step rfl hm1 hs1_eq hag1
        (.step rfl hm2 hs2_eq hag2
          (.step rfl hm3 hs3_eq hag3
            (.step rfl hm4 hs4_eq hag4
              (.step rfl hm5 hs5_eq hag5
                (.step rfl hm6 hs6_eq hag6
                  (.last rfl hm7 hf_eq hag7))))))
    have hf_mem : ∀ p, f.mem p = m p := fun p => by
      rw [hf_eq, cpuStep_jr, hs6_mem, hmem0]
    have hreads_in : ∀ p ∈ Contract.dataBytes e false evs, spec.readable m a p := by
      intro p hp
      simp [Contract.dataBytes, evs, dataAccessesAt, DataAccess.addresses] at hp
      rcases hp with ⟨⟨j, hj, rfl⟩, _⟩ | ⟨⟨j, hj, rfl⟩, _⟩
      · rw [ha0, show (128#64 : Addr) = BitVec.ofNat 64 128 from rfl,
          addr_add_nat a.config 128 (by unfold Fits CONFIG_MIN_VALIDATOR_WITHDRAWABILITY_DELAY at hdel_fit; omega),
          addr_add_nat (a.config + 128) j (by unfold Fits CONFIG_MIN_VALIDATOR_WITHDRAWABILITY_DELAY at hdel_fit; omega)]
        change Within a.config CONFIG_SIZE (addr (a.config + 128 + j))
        dsimp only [Within, addr, Lantern.Reference.addr]
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits CONFIG_MIN_VALIDATOR_WITHDRAWABILITY_DELAY at hdel_fit; omega)]
        unfold CONFIG_SIZE; omega
      · rw [hs1_a0, show (160#64 : Addr) = BitVec.ofNat 64 160 from rfl,
          addr_add_nat a.config 160 (by unfold Fits CONFIG_CHURN_LIMIT_QUOTIENT at hch_fit; omega),
          addr_add_nat (a.config + 160) j (by unfold Fits CONFIG_CHURN_LIMIT_QUOTIENT at hch_fit; omega)]
        change Within a.config CONFIG_SIZE (addr (a.config + 160 + j))
        dsimp only [Within, addr, Lantern.Reference.addr]
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits CONFIG_CHURN_LIMIT_QUOTIENT at hch_fit; omega)]
        unfold CONFIG_SIZE; omega
    have hwrites_in : ∀ p ∈ Contract.dataBytes e true evs, spec.writable m a p := by
      intro p hp
      simp [Contract.dataBytes, evs, dataAccessesAt] at hp
    have hstatus : (f.reg 10).toNat = Status.INVALID_OVERFLOW := by
      rw [hf_eq, cpuStep_jr]; change (s6.reg 10#5).toNat = 4; rw [hs6_a0]; rfl
    have hcalls : Contract.calls e evs = [] := by simp [Contract.calls, evs]
    have hstk : Contract.stackUse e evs = 0 := by
      simp [Contract.stackUse, evs, hs1_sp, hs2_sp, hs3_sp, hs4_sp, hs5_sp, hs6_sp]
      have hlt := (e.cpu.reg 2#5).isLt; omega
    have hproj : Contract.project e f evs =
        { status := Status.INVALID_OVERFLOW
          after := f.mem
          reads := Contract.dataBytes e false evs
          writes := Contract.dataBytes e true evs
          calls := []
          effects := []
          stack := 0
          steps := 7 } := by
      dsimp only [Contract.project]; rw [hstatus, hcalls, hstk]; rfl
    have hret : Contract.Returned e ⟨m7, f⟩ :=
      ⟨by rw [hf_eq, cpuStep_jr]; exact hs6_ra,
       fun r hr => by rw [hf_eq, cpuStep_jr]; exact hs6_pres r hr⟩
    have hreads_eq : Contract.dataBytes e false evs =
        (([⟨false, addr (a.config + 128), 8⟩, ⟨false, addr (a.config + 160), 8⟩].flatMap DataAccess.addresses).filter
          fun p => !decide (Contract.stack e p) && !decide (Contract.image e p)) := by
      simp only [Contract.dataBytes, evs, dataAccessesAt, List.flatMap]
      rw [ha0, hs1_a0, addr_add_nat a.config 128 (by unfold Fits CONFIG_MIN_VALIDATOR_WITHDRAWABILITY_DELAY at hdel_fit; omega),
        addr_add_nat a.config 160 (by unfold Fits CONFIG_CHURN_LIMIT_QUOTIENT at hch_fit; omega)]; rfl
    have hwrites_eq : Contract.dataBytes e true evs =
        (if delayAt m a + churnAt m a / 2 < 2 ^ 64 then
          ((DataAccess.addresses ⟨true, addr a.out, 8⟩).filter
            fun p => !decide (Contract.stack e p) && !decide (Contract.image e p))
         else []) := by
      simp [hsum, Contract.dataBytes, evs, dataAccessesAt]
    exact ⟨⟨m7, f⟩, evs, hwalk, by simp [hsum, hproj], fun h => by omega, fun _ => hf_mem,
      fun p _ => hf_mem p, hreads_in, hwrites_in, hret, hreads_eq, hwrites_eq⟩

/-! ### Full Execution Theorem: Gloas (`gloas`) -/

private theorem step_gloas_err_tail {canRead : Addr → Nat → Bool}
    (e : Contract.Env) (hwin : RAMWindow e.base (forkTextBytes true + 2)) (hba : e.base.toNat % 4 = 0)
    (himg_s0 : ∀ i < forkTextBytes true, e.cpu.mem (e.base + BitVec.ofNat 64 i) = linkedByte true i)
    (himgR' : ∀ q, Within e.base.toNat (forkTextBytes true) q → canRead q 1 = true)
    (hpad : canRead (e.base + BitVec.ofNat 64 (forkTextBytes true)) 1 = true ∧
      canRead (e.base + BitVec.ofNat 64 (forkTextBytes true + 1)) 1 = true)
    (hra0 : (e.cpu.reg 1#5).toNat % 2 = 0)
    (m0 : SailMachine) (s0 : CPU) (hag0 : StateAgrees canRead m0 s0) (hb0 : ScalarBoard m0)
    (hpc : s0.pc = e.base + BitVec.ofNat 64 0x4e)
    (hmem : s0.mem = e.cpu.mem)
    (hra : s0.reg 1#5 = e.cpu.reg 1#5) (hsp : s0.reg 2#5 = e.cpu.reg 2#5)
    (hpres : ∀ r ∈ lp64dPreservedRegs, s0.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) :
    ∃ m1 m2 s1 f,
      stepScalar.run m0 = .ok (some i_li4) m1 ∧
      s1 = cpuStep s0 i_li4 ∧
      stepScalar.run m1 = .ok (some i_jr) m2 ∧
      f = cpuStep s1 i_jr ∧
      StateAgrees canRead m1 s1 ∧
      StateAgrees canRead m2 f ∧
      f.mem = e.cpu.mem ∧
      f.reg 10#5 = 4#64 ∧
      s1.reg 2#5 = e.cpu.reg 2#5 ∧
      Contract.Returned e ⟨m2, f⟩ := by
  obtain ⟨m1, hm1, hb1, hag1⟩ := step_li4_at true m0 s0 e.base 0x4e rfl
    hag0 hb0 hwin hba (hmem ▸ himg_s0) himgR' hpad hpc
  obtain ⟨s1, hs1_eq⟩ : ∃ s1 : CPU, s1 = cpuStep s0 i_li4 := ⟨_, rfl⟩
  rw [← hs1_eq] at hag1
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 0x50 := by
    rw [hs1_eq, cpuStep_li4, cpuPut_pc, cpuAdvance_pc, hpc, BitVec.add_assoc]; rfl
  have hs1_mem : s1.mem = e.cpu.mem := by rw [hs1_eq, cpuStep_li4, cpuPut_mem, cpuAdvance_mem, hmem]
  have hs1_a0 : s1.reg 10#5 = 4#64 := by rw [hs1_eq, cpuStep_li4, cpuPut_reg]; rfl
  have hs1_ra : s1.reg 1#5 = e.cpu.reg 1#5 := by rw [hs1_eq, cpuStep_li4, cpuPut_reg]; simp [hra]
  have hs1_sp : s1.reg 2#5 = e.cpu.reg 2#5 := by rw [hs1_eq, cpuStep_li4, cpuPut_reg]; simp [hsp]
  have hs1_pres : ∀ r ∈ lp64dPreservedRegs, s1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; rw [hs1_eq, cpuStep_li4, cpuPut_reg]
    have hne : BitVec.ofNat 5 r ≠ 10#5 := by
      simp [lp64dPreservedRegs] at hr; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have hne0 : BitVec.ofNat 5 r ≠ 0#5 := by
      simp [lp64dPreservedRegs] at hr; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    simp [hne, hne0, hpres r hr]
  obtain ⟨m2, hm2, _hb2, hag2⟩ := step_ret_at true m1 s1 e.base 0x50 (by simp [forkTextBytes]) (by decide)
    lh1_50 hag1 hb1 hwin hba (hs1_mem ▸ himg_s0) himgR' hpad hs1_pc (hs1_ra ▸ hra0)
  obtain ⟨f, hf_eq⟩ : ∃ f : CPU, f = cpuStep s1 i_jr := ⟨_, rfl⟩
  rw [← hf_eq] at hag2
  refine ⟨m1, m2, s1, f, hm1, hs1_eq, hm2, hf_eq, hag1, hag2, ?_, ?_, hs1_sp, ?_⟩
  · rw [hf_eq, cpuStep_jr]; exact hs1_mem
  · rw [hf_eq, cpuStep_jr]; exact hs1_a0
  · refine ⟨by rw [hf_eq, cpuStep_jr]; exact hs1_ra, fun r hr => by rw [hf_eq, cpuStep_jr]; exact hs1_pres r hr⟩

set_option maxHeartbeats 800000 in
private theorem eval_gloas (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hgloas : a.fork = .gloas)
    (hentry : spec.entry m a)
    (hadm : Contract.Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (hfmatch : ForkMatch e a.fork) :
    ∃ f evs,
      SailWalk e.canRead e.sail e.cpu f.sail f.cpu evs ∧
      Contract.project e f.cpu evs =
        { status := match specVal m a with | some _ => Status.OK | none => Status.INVALID_OVERFLOW
          after := f.cpu.mem
          reads := Contract.dataBytes e false evs
          writes := Contract.dataBytes e true evs
          calls := []
          effects := []
          stack := 0
          steps := evs.length } ∧
      (∀ v, specVal m a = some v → ∀ p, f.cpu.mem p =
        store64Mem m (addr a.out) (BitVec.ofNat 64 v) p) ∧
      (specVal m a = none → ∀ p, f.cpu.mem p = m p) ∧
      (∀ p, ¬spec.writable m a p → f.cpu.mem p = m p) ∧
      (∀ p ∈ Contract.dataBytes e false evs, spec.readable m a p) ∧
      (∀ p ∈ Contract.dataBytes e true evs, spec.writable m a p) ∧
      Contract.Returned e f ∧
      evs.length ≤ 22 ∧
      evs.length =
        (if !(3 * churnGloasAt m a < 2 ^ 64) then 7
         else if !((3 * churnGloasAt m a) * consolidationChurnAt m a < 2 ^ 64) then 10
         else if !(2 * consolidationChurnAt m a < 2 ^ 64) then 13
         else if !(2 * consolidationChurnAt m a + 3 * churnGloasAt m a < 2 ^ 64) then 15
         else if 2 * consolidationChurnAt m a + 3 * churnGloasAt m a = 0 then 16
         else if !(delayAt m a + (((3 * churnGloasAt m a) * consolidationChurnAt m a) /
             (2 * consolidationChurnAt m a + 3 * churnGloasAt m a)) / 2 < 2 ^ 64) then 21
         else 22) ∧
      Contract.dataBytes e false evs =
        (((if (3 * churnGloasAt m a < 2 ^ 64) ∧
              ((3 * churnGloasAt m a) * consolidationChurnAt m a < 2 ^ 64) ∧
              (2 * consolidationChurnAt m a < 2 ^ 64) ∧
              (2 * consolidationChurnAt m a + 3 * churnGloasAt m a < 2 ^ 64) ∧
              (2 * consolidationChurnAt m a + 3 * churnGloasAt m a ≠ 0) then
            [⟨false, addr (a.config + 1368), 8⟩, ⟨false, addr (a.config + 1376), 8⟩, ⟨false, addr (a.config + 128), 8⟩]
          else [⟨false, addr (a.config + 1368), 8⟩, ⟨false, addr (a.config + 1376), 8⟩]).flatMap
            DataAccess.addresses).filter
          fun p => !decide (Contract.stack e p) && !decide (Contract.image e p)) ∧
      Contract.dataBytes e true evs =
        (match specVal m a with
         | some _ => ((DataAccess.addresses ⟨true, addr a.out, 8⟩).filter
             fun p => !decide (Contract.stack e p) && !decide (Contract.image e p))
         | none => []) := by
  obtain ⟨hcfg_al, hcfg_fit, hout_al, hout_fit, _hapart⟩ := hentry
  obtain ⟨v, hv_mem, hv_fk, htb, heoff, hbd, hvw, hpl, himgR, hrw', _hex⟩ := hfmatch
  have hfg : decide (v.imageIdx ≠ 0) = true := by
    rw [variant_imageIdx_eq hv_mem hv_fk]; simp [hgloas]
  have hboard0 : ScalarBoard e.sail := hbd ▸ hadm.board
  have hview0 : StateAgrees e.canRead e.sail e.cpu := hvw ▸ hadm.view
  obtain ⟨hwin, hba, himg_s0, hpad⟩ :
      RAMWindow e.base (forkTextBytes true + 2) ∧ e.base.toNat % 4 = 0 ∧
      (∀ i < forkTextBytes true, e.cpu.mem (e.base + BitVec.ofNat 64 i) = linkedByte true i) ∧
      (e.canRead (e.base + BitVec.ofNat 64 (forkTextBytes true)) 1 = true ∧
       e.canRead (e.base + BitVec.ofNat 64 (forkTextBytes true + 1)) 1 = true) := by
    rw [hfg] at hpl; exact hpl ▸ hadm.placed
  have himgR' : ∀ p, Within e.base.toNat (forkTextBytes true) p → e.canRead p 1 = true := by
    intro p hp; rw [hfg] at himgR; exact (himgR ▸ hadm.imageRead) p hp
  have hpc0 : e.cpu.pc = e.base + BitVec.ofNat 64 0 := by simpa [heoff] using hadm.pc
  have ha0 : e.cpu.reg 10#5 = addr a.config := by
    simpa [argsList, addr, Lantern.Reference.addr] using hadm.argRegs 0 (by simp [argsList])
  have ha1 : e.cpu.reg 11#5 = addr a.out := by
    simpa [argsList, addr, Lantern.Reference.addr] using hadm.argRegs 1 (by simp [argsList])
  have hmem0 : ∀ p, e.cpu.mem p = m p := hadm.memory
  have hm_eq : e.cpu.mem = m := funext hmem0
  have heg_fit : Fits (a.config + CONFIG_CHURN_LIMIT_QUOTIENT_GLOAS) 8 := by
    unfold Fits CONFIG_SIZE at hcfg_fit; unfold Fits CONFIG_CHURN_LIMIT_QUOTIENT_GLOAS; omega
  have heg_al : (a.config + CONFIG_CHURN_LIMIT_QUOTIENT_GLOAS) % 8 = 0 := by
    unfold CONFIG_CHURN_LIMIT_QUOTIENT_GLOAS; omega
  have hcon_fit : Fits (a.config + CONFIG_CONSOLIDATION_CHURN_LIMIT_QUOTIENT) 8 := by
    unfold Fits CONFIG_SIZE at hcfg_fit; unfold Fits CONFIG_CONSOLIDATION_CHURN_LIMIT_QUOTIENT; omega
  have hcon_al : (a.config + CONFIG_CONSOLIDATION_CHURN_LIMIT_QUOTIENT) % 8 = 0 := by
    unfold CONFIG_CONSOLIDATION_CHURN_LIMIT_QUOTIENT; omega
  have hdel_fit : Fits (a.config + CONFIG_MIN_VALIDATOR_WITHDRAWABILITY_DELAY) 8 := by
    unfold Fits CONFIG_SIZE at hcfg_fit; unfold Fits CONFIG_MIN_VALIDATOR_WITHDRAWABILITY_DELAY; omega
  have hdel_al : (a.config + CONFIG_MIN_VALIDATOR_WITHDRAWABILITY_DELAY) % 8 = 0 := by
    unfold CONFIG_MIN_VALIDATOR_WITHDRAWABILITY_DELAY; omega
  have heg_perm : ∀ j < 8,
      e.canRead (addr (a.config + CONFIG_CHURN_LIMIT_QUOTIENT_GLOAS) + BitVec.ofNat 64 j) 1 = true := by
    intro j hj; apply hadm.readPerm
    change Within a.config CONFIG_SIZE (addr (a.config + CONFIG_CHURN_LIMIT_QUOTIENT_GLOAS) + BitVec.ofNat 64 j)
    rw [addr_add_nat _ j (by unfold Fits at heg_fit; omega)]
    dsimp only [Within, addr, Lantern.Reference.addr]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at heg_fit; omega)]
    unfold CONFIG_CHURN_LIMIT_QUOTIENT_GLOAS CONFIG_SIZE; omega
  have hcon_perm : ∀ j < 8,
      e.canRead (addr (a.config + CONFIG_CONSOLIDATION_CHURN_LIMIT_QUOTIENT) + BitVec.ofNat 64 j) 1 = true := by
    intro j hj; apply hadm.readPerm
    change Within a.config CONFIG_SIZE (addr (a.config + CONFIG_CONSOLIDATION_CHURN_LIMIT_QUOTIENT) + BitVec.ofNat 64 j)
    rw [addr_add_nat _ j (by unfold Fits at hcon_fit; omega)]
    dsimp only [Within, addr, Lantern.Reference.addr]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hcon_fit; omega)]
    unfold CONFIG_CONSOLIDATION_CHURN_LIMIT_QUOTIENT CONFIG_SIZE; omega
  have hdel_perm : ∀ j < 8,
      e.canRead (addr (a.config + CONFIG_MIN_VALIDATOR_WITHDRAWABILITY_DELAY) + BitVec.ofNat 64 j) 1 = true := by
    intro j hj; apply hadm.readPerm
    change Within a.config CONFIG_SIZE (addr (a.config + CONFIG_MIN_VALIDATOR_WITHDRAWABILITY_DELAY) + BitVec.ofNat 64 j)
    rw [addr_add_nat _ j (by unfold Fits at hdel_fit; omega)]
    dsimp only [Within, addr, Lantern.Reference.addr]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hdel_fit; omega)]
    unfold CONFIG_MIN_VALIDATOR_WITHDRAWABILITY_DELAY CONFIG_SIZE; omega
  have hout_perm : ∀ j < 8, e.canRead (addr a.out + BitVec.ofNat 64 j) 1 = true := by
    intro j hj; refine (hadm.writePerm _ ?_).1
    dsimp only [spec, ComputeMinEpochsForBlockRequests.spec, writable]
    change Within a.out 8 (addr a.out + BitVec.ofNat 64 j)
    rw [addr_add_nat _ j (by unfold Fits at hout_fit; omega)]
    dsimp only [Within, addr, Lantern.Reference.addr]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hout_fit; omega)]; omega
  have heg_in : ∀ j < 8, spec.readable m a (e.cpu.reg 10#5 + 1368#64 + BitVec.ofNat 64 j) := by
    intro j hj
    rw [ha0, show (1368#64 : Addr) = BitVec.ofNat 64 1368 from rfl,
      addr_add_nat a.config 1368 (by unfold Fits CONFIG_CHURN_LIMIT_QUOTIENT_GLOAS at heg_fit; omega),
      addr_add_nat (a.config + 1368) j (by unfold Fits CONFIG_CHURN_LIMIT_QUOTIENT_GLOAS at heg_fit; omega)]
    change Within a.config CONFIG_SIZE (addr (a.config + 1368 + j))
    dsimp only [Within, addr, Lantern.Reference.addr]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits CONFIG_CHURN_LIMIT_QUOTIENT_GLOAS at heg_fit; omega)]
    unfold CONFIG_SIZE; omega
  have hcon_in : ∀ j < 8, spec.readable m a (e.cpu.reg 10#5 + 1376#64 + BitVec.ofNat 64 j) := by
    intro j hj
    rw [ha0, show (1376#64 : Addr) = BitVec.ofNat 64 1376 from rfl,
      addr_add_nat a.config 1376 (by unfold Fits CONFIG_CONSOLIDATION_CHURN_LIMIT_QUOTIENT at hcon_fit; omega),
      addr_add_nat (a.config + 1376) j (by unfold Fits CONFIG_CONSOLIDATION_CHURN_LIMIT_QUOTIENT at hcon_fit; omega)]
    change Within a.config CONFIG_SIZE (addr (a.config + 1376 + j))
    dsimp only [Within, addr, Lantern.Reference.addr]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits CONFIG_CONSOLIDATION_CHURN_LIMIT_QUOTIENT at hcon_fit; omega)]
    unfold CONFIG_SIZE; omega
  have hdel_in : ∀ j < 8, spec.readable m a (e.cpu.reg 10#5 + 128#64 + BitVec.ofNat 64 j) := by
    intro j hj
    rw [ha0, show (128#64 : Addr) = BitVec.ofNat 64 128 from rfl,
      addr_add_nat a.config 128 (by unfold Fits CONFIG_MIN_VALIDATOR_WITHDRAWABILITY_DELAY at hdel_fit; omega),
      addr_add_nat (a.config + 128) j (by unfold Fits CONFIG_MIN_VALIDATOR_WITHDRAWABILITY_DELAY at hdel_fit; omega)]
    change Within a.config CONFIG_SIZE (addr (a.config + 128 + j))
    dsimp only [Within, addr, Lantern.Reference.addr]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits CONFIG_MIN_VALIDATOR_WITHDRAWABILITY_DELAY at hdel_fit; omega)]
    unfold CONFIG_SIZE; omega
  -- Step 0 (0x00): ld a3, 1368(a0)
  obtain ⟨m1, hm1, hb1, hag1⟩ := by
    have hadd : e.cpu.reg 10#5 + (1368#12 : BitVec 12).signExtend 64 =
        addr (a.config + CONFIG_CHURN_LIMIT_QUOTIENT_GLOAS) := by
      rw [ha0, show (1368#12 : BitVec 12).signExtend 64 = 1368#64 from by decide]
      simpa [CONFIG_CHURN_LIMIT_QUOTIENT_GLOAS] using
        addr_add_nat a.config 1368 (by unfold Fits CONFIG_CHURN_LIMIT_QUOTIENT_GLOAS at heg_fit; omega)
    have hwin_eg : RAMWindow (e.cpu.reg 10#5 + (1368#12 : BitVec 12).signExtend 64) 8 := by
      rw [hadd]
      exact ramWindow8_of (by unfold Fits at heg_fit; simp [addr, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : a.config + CONFIG_CHURN_LIMIT_QUOTIENT_GLOAS < 2 ^ 64)]; omega) hrw' heg_perm
    have hal_eg : (e.cpu.reg 10#5 + (1368#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
      rw [hadd]; simp [addr, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by unfold Fits at heg_fit; omega : a.config + CONFIG_CHURN_LIMIT_QUOTIENT_GLOAS < 2 ^ 64), heg_al]
    have hspan_eg : canReadSpan e.canRead (e.cpu.reg 10#5 + (1368#12 : BitVec 12).signExtend 64) 8 = true := by
      rw [hadd]; exact canReadSpan_of 8 heg_perm
    exact step_base_gpr true e.sail e.cpu e.base 0 (by simp [forkTextBytes]) (by decide)
      0x55853683#32 lw1_00 (by decide) i_ld_eg (dec_ld_eg e.sail hboard0)
      13#5 (read64Mem e.cpu.mem (e.cpu.reg 10#5 + 1368#64))
      (by
        have hbd := hboard0.of_system (SystemRegistersAgree.setNextPC e.sail (cpuAdvance e.cpu 4).pc)
        have hrg := hview0.regs.next (cpuAdvance e.cpu 4).pc
        have hrm := hview0.ram.of_mem_eq (after := setNextPC e.sail (cpuAdvance e.cpu 4).pc) rfl
        have hexec := execute_LOAD8_RAM (setNextPC e.sail (cpuAdvance e.cpu 4).pc) e.cpu 10#5 13#5 1368#12
          hbd hrg hrm hwin_eg hal_eg hspan_eg
        simpa [i_ld_eg, show (1368#12 : BitVec 12).signExtend 64 = 1368#64 from by decide] using hexec)
      hview0 hboard0 hwin hba himg_s0 himgR' hpad hpc0 (cpuStep_ld_eg e.cpu)
  obtain ⟨s1, hs1_eq⟩ : ∃ s1 : CPU, s1 = cpuStep e.cpu i_ld_eg := ⟨_, rfl⟩
  rw [← hs1_eq] at hag1
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 4 := by
    rw [hs1_eq, cpuStep_ld_eg, cpuPut_pc, cpuAdvance_pc, hpc0, BitVec.add_assoc]; rfl
  have hs1_mem : s1.mem = e.cpu.mem := by rw [hs1_eq, cpuStep_ld_eg, cpuPut_mem, cpuAdvance_mem]
  have hs1_a0 : s1.reg 10#5 = addr a.config := by rw [hs1_eq, cpuStep_ld_eg, cpuPut_reg]; simp [ha0]
  have hs1_a1 : s1.reg 11#5 = addr a.out := by rw [hs1_eq, cpuStep_ld_eg, cpuPut_reg]; simp [ha1]
  have hs1_a3 : s1.reg 13#5 = BitVec.ofNat 64 (churnGloasAt m a) := by
    rw [hs1_eq, cpuStep_ld_eg, cpuPut_reg]
    simp [ha0, hm_eq, addr_add_nat a.config 1368 (by unfold Fits CONFIG_CHURN_LIMIT_QUOTIENT_GLOAS at heg_fit; omega)]
    rw [show CONFIG_CHURN_LIMIT_QUOTIENT_GLOAS = 1368 from rfl] at heg_fit
    rw [read64Mem_eq_ofNat_u64At m _ heg_fit]; rfl
  have hs1_ra : s1.reg 1#5 = e.cpu.reg 1#5 := by rw [hs1_eq, cpuStep_ld_eg, cpuPut_reg]; simp
  have hs1_sp : s1.reg 2#5 = e.cpu.reg 2#5 := by rw [hs1_eq, cpuStep_ld_eg, cpuPut_reg]; simp
  have hs1_pres : ∀ r ∈ lp64dPreservedRegs, s1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; rw [hs1_eq, cpuStep_ld_eg, cpuPut_reg]
    have hne : BitVec.ofNat 5 r ≠ 13#5 := by
      simp [lp64dPreservedRegs] at hr; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have hne0 : BitVec.ofNat 5 r ≠ 0#5 := by
      simp [lp64dPreservedRegs] at hr; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    simp [hne, hne0]
  -- Step 1 (0x04): ld a4, 1376(a0)
  obtain ⟨m2, hm2, hb2, hag2⟩ := by
    have hadd : s1.reg 10#5 + (1376#12 : BitVec 12).signExtend 64 =
        addr (a.config + CONFIG_CONSOLIDATION_CHURN_LIMIT_QUOTIENT) := by
      rw [hs1_a0, show (1376#12 : BitVec 12).signExtend 64 = 1376#64 from by decide]
      simpa [CONFIG_CONSOLIDATION_CHURN_LIMIT_QUOTIENT] using
        addr_add_nat a.config 1376 (by unfold Fits CONFIG_CONSOLIDATION_CHURN_LIMIT_QUOTIENT at hcon_fit; omega)
    have hwin_con : RAMWindow (s1.reg 10#5 + (1376#12 : BitVec 12).signExtend 64) 8 := by
      rw [hadd]
      exact ramWindow8_of (by unfold Fits at hcon_fit; simp [addr, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : a.config + CONFIG_CONSOLIDATION_CHURN_LIMIT_QUOTIENT < 2 ^ 64)]; omega) hrw' hcon_perm
    have hal_con : (s1.reg 10#5 + (1376#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
      rw [hadd]; simp [addr, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by unfold Fits at hcon_fit; omega : a.config + CONFIG_CONSOLIDATION_CHURN_LIMIT_QUOTIENT < 2 ^ 64), hcon_al]
    have hspan_con : canReadSpan e.canRead (s1.reg 10#5 + (1376#12 : BitVec 12).signExtend 64) 8 = true := by
      rw [hadd]; exact canReadSpan_of 8 hcon_perm
    exact step_base_gpr true m1 s1 e.base 4 (by simp [forkTextBytes]) (by decide)
      0x56053703#32 lw1_04 (by decide) i_ld_con (dec_ld_con m1 hb1)
      14#5 (read64Mem s1.mem (s1.reg 10#5 + 1376#64))
      (by
        have hbd := hb1.of_system (SystemRegistersAgree.setNextPC m1 (cpuAdvance s1 4).pc)
        have hrg := hag1.regs.next (cpuAdvance s1 4).pc
        have hrm := hag1.ram.of_mem_eq (after := setNextPC m1 (cpuAdvance s1 4).pc) rfl
        have hexec := execute_LOAD8_RAM (setNextPC m1 (cpuAdvance s1 4).pc) s1 10#5 14#5 1376#12
          hbd hrg hrm hwin_con hal_con hspan_con
        simpa [i_ld_con, show (1376#12 : BitVec 12).signExtend 64 = 1376#64 from by decide] using hexec)
      hag1 hb1 hwin hba (hs1_mem ▸ himg_s0) himgR' hpad hs1_pc (cpuStep_ld_con s1)
  obtain ⟨s2, hs2_eq⟩ : ∃ s2 : CPU, s2 = cpuStep s1 i_ld_con := ⟨_, rfl⟩
  rw [← hs2_eq] at hag2
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 8 := by
    rw [hs2_eq, cpuStep_ld_con, cpuPut_pc, cpuAdvance_pc, hs1_pc, BitVec.add_assoc]; rfl
  have hs2_mem : s2.mem = e.cpu.mem := by rw [hs2_eq, cpuStep_ld_con, cpuPut_mem, cpuAdvance_mem, hs1_mem]
  have hs2_a0 : s2.reg 10#5 = addr a.config := by rw [hs2_eq, cpuStep_ld_con, cpuPut_reg]; simp [hs1_a0]
  have hs2_a1 : s2.reg 11#5 = addr a.out := by rw [hs2_eq, cpuStep_ld_con, cpuPut_reg]; simp [hs1_a1]
  have hs2_a3 : s2.reg 13#5 = BitVec.ofNat 64 (churnGloasAt m a) := by rw [hs2_eq, cpuStep_ld_con, cpuPut_reg]; simp [hs1_a3]
  have hs2_a4 : s2.reg 14#5 = BitVec.ofNat 64 (consolidationChurnAt m a) := by
    rw [hs2_eq, cpuStep_ld_con, cpuPut_reg]
    simp [hs1_a0, hs1_mem, hm_eq, addr_add_nat a.config 1376 (by unfold Fits CONFIG_CONSOLIDATION_CHURN_LIMIT_QUOTIENT at hcon_fit; omega)]
    rw [show CONFIG_CONSOLIDATION_CHURN_LIMIT_QUOTIENT = 1376 from rfl] at hcon_fit
    rw [read64Mem_eq_ofNat_u64At m _ hcon_fit]; rfl
  have hs2_ra : s2.reg 1#5 = e.cpu.reg 1#5 := by rw [hs2_eq, cpuStep_ld_con, cpuPut_reg]; simp [hs1_ra]
  have hs2_sp : s2.reg 2#5 = e.cpu.reg 2#5 := by rw [hs2_eq, cpuStep_ld_con, cpuPut_reg]; simp [hs1_sp]
  have hs2_pres : ∀ r ∈ lp64dPreservedRegs, s2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; rw [hs2_eq, cpuStep_ld_con, cpuPut_reg]
    have hne : BitVec.ofNat 5 r ≠ 14#5 := by
      simp [lp64dPreservedRegs] at hr; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have hne0 : BitVec.ofNat 5 r ≠ 0#5 := by
      simp [lp64dPreservedRegs] at hr; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    simp [hne, hne0, hs1_pres r hr]
  -- Step 2 (0x08): c.li a5, 3
  obtain ⟨m3, hm3, hb3, hag3⟩ := by
    let exp : instruction := .Make_instruction_I (.ITYPE (3#12, zreg, .Regidx 15#5, .ADDI))
    exact step_rvc_gpr_exp true m2 s2 e.base 8 (by simp [forkTextBytes]) (by decide)
      0x478d#16 lh1_08 (by decide) i_cli3 exp (dec_cli3 m2 hb2) 15#5 3#64
      (by simp [executeSupported, executeScalar, exp, sign_extend, Sail.BitVec.signExtend])
      (by
        have hrg := hag2.regs.next (cpuAdvance s2 2).pc
        have hexec := exec_ITYPE (setNextPC m2 (cpuAdvance s2 2).pc) s2 hrg
          ((3#6 : BitVec 6).signExtend 12) 0#5 15#5 .ADDI
        have h0 : s2.reg 0#5 = 0#64 := rfl
        have hz : zreg = .Regidx 0#5 := rfl
        dsimp only [exp]; rw [hz]
        simpa [h0, show ((3#6 : BitVec 6).signExtend 12).signExtend 64 = 3#64 from by decide] using hexec)
      hag2 hb2 hwin hba (hs2_mem ▸ himg_s0) himgR' hpad hs2_pc (cpuStep_cli3 s2)
  obtain ⟨s3, hs3_eq⟩ : ∃ s3 : CPU, s3 = cpuStep s2 i_cli3 := ⟨_, rfl⟩
  rw [← hs3_eq] at hag3
  have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 0x0a := by
    rw [hs3_eq, cpuStep_cli3, cpuPut_pc, cpuAdvance_pc, hs2_pc, BitVec.add_assoc]; rfl
  have hs3_mem : s3.mem = e.cpu.mem := by rw [hs3_eq, cpuStep_cli3, cpuPut_mem, cpuAdvance_mem, hs2_mem]
  have hs3_a0 : s3.reg 10#5 = addr a.config := by rw [hs3_eq, cpuStep_cli3, cpuPut_reg]; simp [hs2_a0]
  have hs3_a1 : s3.reg 11#5 = addr a.out := by rw [hs3_eq, cpuStep_cli3, cpuPut_reg]; simp [hs2_a1]
  have hs3_a3 : s3.reg 13#5 = BitVec.ofNat 64 (churnGloasAt m a) := by rw [hs3_eq, cpuStep_cli3, cpuPut_reg]; simp [hs2_a3]
  have hs3_a4 : s3.reg 14#5 = BitVec.ofNat 64 (consolidationChurnAt m a) := by rw [hs3_eq, cpuStep_cli3, cpuPut_reg]; simp [hs2_a4]
  have hs3_a5 : s3.reg 15#5 = 3#64 := by rw [hs3_eq, cpuStep_cli3, cpuPut_reg]; rfl
  have hs3_ra : s3.reg 1#5 = e.cpu.reg 1#5 := by rw [hs3_eq, cpuStep_cli3, cpuPut_reg]; simp [hs2_ra]
  have hs3_sp : s3.reg 2#5 = e.cpu.reg 2#5 := by rw [hs3_eq, cpuStep_cli3, cpuPut_reg]; simp [hs2_sp]
  have hs3_pres : ∀ r ∈ lp64dPreservedRegs, s3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; rw [hs3_eq, cpuStep_cli3, cpuPut_reg]
    have hne : BitVec.ofNat 5 r ≠ 15#5 := by
      simp [lp64dPreservedRegs] at hr; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have hne0 : BitVec.ofNat 5 r ≠ 0#5 := by
      simp [lp64dPreservedRegs] at hr; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    simp [hne, hne0, hs2_pres r hr]
  -- Step 3 (0x0a): mulhu t0, a3, a5
  obtain ⟨m4, hm4, hb4, hag4⟩ := step_base_gpr true m3 s3 e.base 0x0a (by simp [forkTextBytes]) (by decide)
    0x02f6b2b3#32 lw1_0a (by decide) i_mulhu_3e (dec_mulhu_3e m3 hb3)
    5#5 (BitVec.ofNat 64 (((s3.reg 13#5).toNat * (s3.reg 15#5).toNat) / 2 ^ 64))
    (by simpa [i_mulhu_3e, mult_unsigned_high] using exec_MUL_run (setNextPC m3 (cpuAdvance s3 4).pc) s3 (hag3.regs.next _) 15#5 13#5 5#5 { result_part := .High, signed_rs1 := .Unsigned, signed_rs2 := .Unsigned })
    hag3 hb3 hwin hba (hs3_mem ▸ himg_s0) himgR' hpad hs3_pc (cpuStep_mulhu_3e s3)
  obtain ⟨s4, hs4_eq⟩ : ∃ s4 : CPU, s4 = cpuStep s3 i_mulhu_3e := ⟨_, rfl⟩
  rw [← hs4_eq] at hag4
  have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 0x0e := by
    rw [hs4_eq, cpuStep_mulhu_3e, cpuPut_pc, cpuAdvance_pc, hs3_pc, BitVec.add_assoc]; rfl
  have hs4_mem : s4.mem = e.cpu.mem := by rw [hs4_eq, cpuStep_mulhu_3e, cpuPut_mem, cpuAdvance_mem, hs3_mem]
  have hs4_a0 : s4.reg 10#5 = addr a.config := by rw [hs4_eq, cpuStep_mulhu_3e, cpuPut_reg]; simp [hs3_a0]
  have hs4_a1 : s4.reg 11#5 = addr a.out := by rw [hs4_eq, cpuStep_mulhu_3e, cpuPut_reg]; simp [hs3_a1]
  have hs4_a3 : s4.reg 13#5 = BitVec.ofNat 64 (churnGloasAt m a) := by rw [hs4_eq, cpuStep_mulhu_3e, cpuPut_reg]; simp [hs3_a3]
  have hs4_a4 : s4.reg 14#5 = BitVec.ofNat 64 (consolidationChurnAt m a) := by rw [hs4_eq, cpuStep_mulhu_3e, cpuPut_reg]; simp [hs3_a4]
  have hs4_a5 : s4.reg 15#5 = 3#64 := by rw [hs4_eq, cpuStep_mulhu_3e, cpuPut_reg]; simp [hs3_a5]
  have hs4_t0 : s4.reg 5#5 = BitVec.ofNat 64 (((3 * churnGloasAt m a) / 2 ^ 64)) := by
    rw [hs4_eq, cpuStep_mulhu_3e, cpuPut_reg]; simp [hs3_a3, hs3_a5]
    dsimp only [churnGloasAt]
    rw [Nat.mod_eq_of_lt (SailData.Mem.u64At_lt m _), Nat.mul_comm]
  have hs4_ra : s4.reg 1#5 = e.cpu.reg 1#5 := by rw [hs4_eq, cpuStep_mulhu_3e, cpuPut_reg]; simp [hs3_ra]
  have hs4_sp : s4.reg 2#5 = e.cpu.reg 2#5 := by rw [hs4_eq, cpuStep_mulhu_3e, cpuPut_reg]; simp [hs3_sp]
  have hs4_pres : ∀ r ∈ lp64dPreservedRegs, s4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; rw [hs4_eq, cpuStep_mulhu_3e, cpuPut_reg]
    have hne : BitVec.ofNat 5 r ≠ 5#5 := by
      simp [lp64dPreservedRegs] at hr; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have hne0 : BitVec.ofNat 5 r ≠ 0#5 := by
      simp [lp64dPreservedRegs] at hr; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    simp [hne, hne0, hs3_pres r hr]
  -- Step 4 (0x0e): bne t0, x0, +64 (target 0x4e)
  obtain ⟨m5, hm5, hb5, hag5⟩ := step_base_branch true m4 s4 e.base 0x0e (by simp [forkTextBytes]) (by decide)
    0x04029063#32 lw1_0e (by decide) i_bne1 (dec_bne1 m4 hb4)
    (decide (s4.reg 5#5 ≠ 0#64)) (s4.pc + 64#64)
    (by
      have hbd := hb4.of_system (SystemRegistersAgree.setNextPC m4 (cpuAdvance s4 4).pc)
      have hrg := hag4.regs.next (cpuAdvance s4 4).pc
      have hpc2 : s4.pc.toNat % 2 = 0 := by rw [hs4_pc]; exact pc_mod2 true e.base hba hwin 0x0e (by simp [forkTextBytes]) (by decide)
      have hexec := run_BTYPE_BNE (setNextPC m4 (cpuAdvance s4 4).pc) s4 hrg hbd 5#5 0#5 64#13 (by decide) hpc2
      have h0 : s4.reg 0#5 = 0#64 := rfl
      have himm : (64#13 : BitVec 13).signExtend 64 = 64#64 := by decide
      rw [h0, himm] at hexec
      by_cases hne : s4.reg 5#5 ≠ 0#64
      · rw [ite_eq_left (by simp [hne])]; rw [ite_eq_left hne] at hexec; exact hexec
      · rw [ite_eq_right (by simp [hne])]; rw [ite_eq_right hne] at hexec; exact hexec)
    hag4 hb4 hwin hba (hs4_mem ▸ himg_s0) himgR' hpad hs4_pc
    (by
      rw [cpuStep_bne1]
      by_cases hne : s4.reg 5#5 ≠ 0#64 <;> simp [hne])
  obtain ⟨s5, hs5_eq⟩ : ∃ s5 : CPU, s5 = cpuStep s4 i_bne1 := ⟨_, rfl⟩
  rw [← hs5_eq] at hag5
  have h1_iff : s4.reg 5#5 = 0#64 ↔ 3 * churnGloasAt m a < 2 ^ 64 := by
    rw [hs4_t0]; exact mulhu_eq_zero_iff 3 (churnGloasAt m a) (by decide) (SailData.Mem.u64At_lt m _)
  by_cases hc1 : 3 * churnGloasAt m a < 2 ^ 64
  rotate_left
  · -- Overflow at hc1 (7 steps)
    have hne : s4.reg 5#5 ≠ 0#64 := fun h => hc1 (h1_iff.mp h)
    have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 0x4e := by
      rw [hs5_eq, cpuStep_bne1]; rw [ite_eq_left hne, hs4_pc, BitVec.add_assoc]; rfl
    have hs5_mem : s5.mem = e.cpu.mem := by
      rw [hs5_eq, cpuStep_bne1]; rw [ite_eq_left hne]; exact hs4_mem
    have hs5_ra : s5.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs5_eq, cpuStep_bne1]; rw [ite_eq_left hne]; exact hs4_ra
    have hs5_sp : s5.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs5_eq, cpuStep_bne1]; rw [ite_eq_left hne]; exact hs4_sp
    have hs5_pres : ∀ r ∈ lp64dPreservedRegs, s5.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs5_eq, cpuStep_bne1]; rw [ite_eq_left hne]; exact hs4_pres r hr
    obtain ⟨m6, m7, s6, f, hm6, hs6_eq, hm7, hf_eq, hag6, hag7, hf_mem, hf_a0, hs6_sp, hret⟩ :=
      step_gloas_err_tail e hwin hba himg_s0 himgR' hpad hadm.raEven m5 s5 hag5 hb5
        hs5_pc hs5_mem hs5_ra hs5_sp hs5_pres
    let evs : List Event :=
      [⟨e.cpu.pc, e.cpu.reg 2#5, dataAccessesAt e.cpu i_ld_eg, none⟩,
       ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 i_ld_con, none⟩,
       ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 i_cli3, none⟩,
       ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 i_mulhu_3e, none⟩,
       ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 i_bne1, none⟩,
       ⟨s5.pc, s5.reg 2#5, dataAccessesAt s5 i_li4, none⟩,
       ⟨s6.pc, s6.reg 2#5, dataAccessesAt s6 i_jr, none⟩]
    have hwalk : SailWalk e.canRead e.sail e.cpu m7 f evs :=
      .step rfl hm1 hs1_eq hag1
        (.step rfl hm2 hs2_eq hag2
          (.step rfl hm3 hs3_eq hag3
            (.step rfl hm4 hs4_eq hag4
              (.step rfl hm5 hs5_eq hag5
                (.step rfl hm6 hs6_eq hag6
                  (.last rfl hm7 hf_eq hag7))))))
    have hsp_val : specVal m a = none := by simp [specVal, hgloas, gloasSpec, hc1]
    have hreads_in : ∀ p ∈ Contract.dataBytes e false evs, spec.readable m a p := by
      intro p hp
      simp [Contract.dataBytes, evs, dataAccessesAt, DataAccess.addresses] at hp
      rcases hp with ⟨⟨j, hj, rfl⟩, _⟩ | ⟨⟨j, hj, rfl⟩, _⟩
      · exact heg_in j hj
      · rw [hs1_a0, ← ha0]; exact hcon_in j hj
    have hwrites_in : ∀ p ∈ Contract.dataBytes e true evs, spec.writable m a p := by
      intro p hp; simp [Contract.dataBytes, evs, dataAccessesAt] at hp
    have hproj : Contract.project e f evs =
        { status := Status.INVALID_OVERFLOW
          after := f.mem
          reads := Contract.dataBytes e false evs
          writes := Contract.dataBytes e true evs
          calls := []
          effects := []
          stack := 0
          steps := evs.length } := by
      have hst : (f.reg 10).toNat = Status.INVALID_OVERFLOW := by change (f.reg 10#5).toNat = 4; rw [hf_a0]; rfl
      have hcl : Contract.calls e evs = [] := by simp [Contract.calls, evs]
      have hsk : Contract.stackUse e evs = 0 := by
        simp [Contract.stackUse, evs, hs1_sp, hs2_sp, hs3_sp, hs4_sp, hs5_sp, hs6_sp]
        have hlt := (e.cpu.reg 2#5).isLt; omega
      dsimp only [Contract.project]; rw [hst, hcl, hsk]
    exact ⟨⟨m7, f⟩, evs, hwalk, by rw [hsp_val]; exact hproj, fun v hv => by simp [hsp_val] at hv,
      fun _ p => by rw [hf_mem, hmem0], fun p _ => by rw [hf_mem, hmem0],
      hreads_in, hwrites_in, hret, by simp [evs],
      by simp [List.length, evs, hc1],
      by simp [Contract.dataBytes, evs, dataAccessesAt, hc1, ha0, hs1_a0,
           addr_add_nat a.config 1368 (by unfold Fits CONFIG_CHURN_LIMIT_QUOTIENT_GLOAS at heg_fit; omega),
           addr_add_nat a.config 1376 (by unfold Fits CONFIG_CONSOLIDATION_CHURN_LIMIT_QUOTIENT at hcon_fit; omega)],
      by simp [hsp_val, Contract.dataBytes, evs, dataAccessesAt]⟩
  · -- Continue from hc1
    have hnot1 : ¬ (s4.reg 5#5 ≠ 0#64) := fun hne => hne (h1_iff.mpr hc1)
    have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 0x12 := by
      rw [hs5_eq, cpuStep_bne1]; rw [ite_eq_right hnot1, cpuAdvance_pc, hs4_pc, BitVec.add_assoc]; rfl
    have hs5_mem : s5.mem = e.cpu.mem := by
      rw [hs5_eq, cpuStep_bne1]; rw [ite_eq_right hnot1, cpuAdvance_mem, hs4_mem]
    have hs5_a0 : s5.reg 10#5 = addr a.config := by
      rw [hs5_eq, cpuStep_bne1]; rw [ite_eq_right hnot1]; exact hs4_a0
    have hs5_a1 : s5.reg 11#5 = addr a.out := by
      rw [hs5_eq, cpuStep_bne1]; rw [ite_eq_right hnot1]; exact hs4_a1
    have hs5_a3 : s5.reg 13#5 = BitVec.ofNat 64 (churnGloasAt m a) := by
      rw [hs5_eq, cpuStep_bne1]; rw [ite_eq_right hnot1]; exact hs4_a3
    have hs5_a4 : s5.reg 14#5 = BitVec.ofNat 64 (consolidationChurnAt m a) := by
      rw [hs5_eq, cpuStep_bne1]; rw [ite_eq_right hnot1]; exact hs4_a4
    have hs5_a5 : s5.reg 15#5 = 3#64 := by
      rw [hs5_eq, cpuStep_bne1]; rw [ite_eq_right hnot1]; exact hs4_a5
    have hs5_ra : s5.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs5_eq, cpuStep_bne1]; rw [ite_eq_right hnot1]; exact hs4_ra
    have hs5_sp : s5.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs5_eq, cpuStep_bne1]; rw [ite_eq_right hnot1]; exact hs4_sp
    have hs5_pres : ∀ r ∈ lp64dPreservedRegs, s5.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs5_eq, cpuStep_bne1]; rw [ite_eq_right hnot1]; exact hs4_pres r hr
    -- Step 5 (0x12): mul a3, a3, a5
    obtain ⟨m6, hm6, hb6, hag6⟩ := step_base_gpr true m5 s5 e.base 0x12 (by simp [forkTextBytes]) (by decide)
      0x02f686b3#32 lw1_12 (by decide) i_mul_3e (dec_mul_3e m5 hb5)
      13#5 (BitVec.ofNat 64 (((s5.reg 13#5).toNat * (s5.reg 15#5).toNat) % 2 ^ 64))
      (by simpa [i_mul_3e, mult_signed_low] using exec_MUL_run (setNextPC m5 (cpuAdvance s5 4).pc) s5 (hag5.regs.next _) 15#5 13#5 13#5 { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed })
      hag5 hb5 hwin hba (hs5_mem ▸ himg_s0) himgR' hpad hs5_pc (cpuStep_mul_3e s5)
    obtain ⟨s6, hs6_eq⟩ : ∃ s6 : CPU, s6 = cpuStep s5 i_mul_3e := ⟨_, rfl⟩
    rw [← hs6_eq] at hag6
    have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 0x16 := by
      rw [hs6_eq, cpuStep_mul_3e, cpuPut_pc, cpuAdvance_pc, hs5_pc, BitVec.add_assoc]; rfl
    have hs6_mem : s6.mem = e.cpu.mem := by rw [hs6_eq, cpuStep_mul_3e, cpuPut_mem, cpuAdvance_mem, hs5_mem]
    have hs6_a0 : s6.reg 10#5 = addr a.config := by rw [hs6_eq, cpuStep_mul_3e, cpuPut_reg]; simp [hs5_a0]
    have hs6_a1 : s6.reg 11#5 = addr a.out := by rw [hs6_eq, cpuStep_mul_3e, cpuPut_reg]; simp [hs5_a1]
    have hs6_a3 : s6.reg 13#5 = BitVec.ofNat 64 (3 * churnGloasAt m a) := by
      rw [hs6_eq, cpuStep_mul_3e, cpuPut_reg]; simp [hs5_a3, hs5_a5]
      rw [Nat.mul_comm, Nat.mod_eq_of_lt hc1]
    have hs6_a4 : s6.reg 14#5 = BitVec.ofNat 64 (consolidationChurnAt m a) := by rw [hs6_eq, cpuStep_mul_3e, cpuPut_reg]; simp [hs5_a4]
    have hs6_ra : s6.reg 1#5 = e.cpu.reg 1#5 := by rw [hs6_eq, cpuStep_mul_3e, cpuPut_reg]; simp [hs5_ra]
    have hs6_sp : s6.reg 2#5 = e.cpu.reg 2#5 := by rw [hs6_eq, cpuStep_mul_3e, cpuPut_reg]; simp [hs5_sp]
    have hs6_pres : ∀ r ∈ lp64dPreservedRegs, s6.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs6_eq, cpuStep_mul_3e, cpuPut_reg]
      have hne : BitVec.ofNat 5 r ≠ 13#5 := by
        simp [lp64dPreservedRegs] at hr; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      have hne0 : BitVec.ofNat 5 r ≠ 0#5 := by
        simp [lp64dPreservedRegs] at hr; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      simp [hne, hne0, hs5_pres r hr]
    -- Step 6 (0x16): mulhu t0, a3, a4
    obtain ⟨m7, hm7, hb7, hag7⟩ := step_base_gpr true m6 s6 e.base 0x16 (by simp [forkTextBytes]) (by decide)
      0x02e6b2b3#32 lw1_16 (by decide) i_mulhu_3ec (dec_mulhu_3ec m6 hb6)
      5#5 (BitVec.ofNat 64 (((s6.reg 13#5).toNat * (s6.reg 14#5).toNat) / 2 ^ 64))
      (by simpa [i_mulhu_3ec, mult_unsigned_high] using exec_MUL_run (setNextPC m6 (cpuAdvance s6 4).pc) s6 (hag6.regs.next _) 14#5 13#5 5#5 { result_part := .High, signed_rs1 := .Unsigned, signed_rs2 := .Unsigned })
      hag6 hb6 hwin hba (hs6_mem ▸ himg_s0) himgR' hpad hs6_pc (cpuStep_mulhu_3ec s6)
    obtain ⟨s7, hs7_eq⟩ : ∃ s7 : CPU, s7 = cpuStep s6 i_mulhu_3ec := ⟨_, rfl⟩
    rw [← hs7_eq] at hag7
    have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 0x1a := by
      rw [hs7_eq, cpuStep_mulhu_3ec, cpuPut_pc, cpuAdvance_pc, hs6_pc, BitVec.add_assoc]; rfl
    have hs7_mem : s7.mem = e.cpu.mem := by rw [hs7_eq, cpuStep_mulhu_3ec, cpuPut_mem, cpuAdvance_mem, hs6_mem]
    have hs7_a0 : s7.reg 10#5 = addr a.config := by rw [hs7_eq, cpuStep_mulhu_3ec, cpuPut_reg]; simp [hs6_a0]
    have hs7_a1 : s7.reg 11#5 = addr a.out := by rw [hs7_eq, cpuStep_mulhu_3ec, cpuPut_reg]; simp [hs6_a1]
    have hs7_a3 : s7.reg 13#5 = BitVec.ofNat 64 (3 * churnGloasAt m a) := by rw [hs7_eq, cpuStep_mulhu_3ec, cpuPut_reg]; simp [hs6_a3]
    have hs7_a4 : s7.reg 14#5 = BitVec.ofNat 64 (consolidationChurnAt m a) := by rw [hs7_eq, cpuStep_mulhu_3ec, cpuPut_reg]; simp [hs6_a4]
    have hs7_t0 : s7.reg 5#5 = BitVec.ofNat 64 (((3 * churnGloasAt m a) * consolidationChurnAt m a) / 2 ^ 64) := by
      rw [hs7_eq, cpuStep_mulhu_3ec, cpuPut_reg]; simp [hs6_a3, hs6_a4]
      have hcon_lt : consolidationChurnAt m a < 2 ^ 64 := SailData.Mem.u64At_lt m _
      rw [Nat.mod_eq_of_lt hc1, Nat.mod_eq_of_lt hcon_lt]
    have hs7_ra : s7.reg 1#5 = e.cpu.reg 1#5 := by rw [hs7_eq, cpuStep_mulhu_3ec, cpuPut_reg]; simp [hs6_ra]
    have hs7_sp : s7.reg 2#5 = e.cpu.reg 2#5 := by rw [hs7_eq, cpuStep_mulhu_3ec, cpuPut_reg]; simp [hs6_sp]
    have hs7_pres : ∀ r ∈ lp64dPreservedRegs, s7.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs7_eq, cpuStep_mulhu_3ec, cpuPut_reg]
      have hne : BitVec.ofNat 5 r ≠ 5#5 := by
        simp [lp64dPreservedRegs] at hr; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      have hne0 : BitVec.ofNat 5 r ≠ 0#5 := by
        simp [lp64dPreservedRegs] at hr; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      simp [hne, hne0, hs6_pres r hr]
    -- Step 7 (0x1a): bne t0, x0, +52 (target 0x4e)
    obtain ⟨m8, hm8, hb8, hag8⟩ := step_base_branch true m7 s7 e.base 0x1a (by simp [forkTextBytes]) (by decide)
      0x02029a63#32 lw1_1a (by decide) i_bne2 (dec_bne2 m7 hb7)
      (decide (s7.reg 5#5 ≠ 0#64)) (s7.pc + 52#64)
      (by
        have hbd := hb7.of_system (SystemRegistersAgree.setNextPC m7 (cpuAdvance s7 4).pc)
        have hrg := hag7.regs.next (cpuAdvance s7 4).pc
        have hpc2 : s7.pc.toNat % 2 = 0 := by rw [hs7_pc]; exact pc_mod2 true e.base hba hwin 0x1a (by simp [forkTextBytes]) (by decide)
        have hexec := run_BTYPE_BNE (setNextPC m7 (cpuAdvance s7 4).pc) s7 hrg hbd 5#5 0#5 52#13 (by decide) hpc2
        have h0 : s7.reg 0#5 = 0#64 := rfl
        have himm : (52#13 : BitVec 13).signExtend 64 = 52#64 := by decide
        rw [h0, himm] at hexec
        by_cases hne : s7.reg 5#5 ≠ 0#64
        · rw [ite_eq_left (by simp [hne])]; rw [ite_eq_left hne] at hexec; exact hexec
        · rw [ite_eq_right (by simp [hne])]; rw [ite_eq_right hne] at hexec; exact hexec)
      hag7 hb7 hwin hba (hs7_mem ▸ himg_s0) himgR' hpad hs7_pc
      (by rw [cpuStep_bne2]; by_cases hne : s7.reg 5#5 ≠ 0#64 <;> simp [hne])
    obtain ⟨s8, hs8_eq⟩ : ∃ s8 : CPU, s8 = cpuStep s7 i_bne2 := ⟨_, rfl⟩
    rw [← hs8_eq] at hag8
    have h2_iff : s7.reg 5#5 = 0#64 ↔ (3 * churnGloasAt m a) * consolidationChurnAt m a < 2 ^ 64 := by
      rw [hs7_t0]; exact mulhu_eq_zero_iff (3 * churnGloasAt m a) (consolidationChurnAt m a) hc1 (SailData.Mem.u64At_lt m _)
    by_cases hc2 : (3 * churnGloasAt m a) * consolidationChurnAt m a < 2 ^ 64
    rotate_left
    · have hne : s7.reg 5#5 ≠ 0#64 := fun h => hc2 (h2_iff.mp h)
      have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 0x4e := by
        rw [hs8_eq, cpuStep_bne2]; rw [ite_eq_left hne, hs7_pc, BitVec.add_assoc]; rfl
      have hs8_mem : s8.mem = e.cpu.mem := by rw [hs8_eq, cpuStep_bne2]; rw [ite_eq_left hne]; exact hs7_mem
      have hs8_ra : s8.reg 1#5 = e.cpu.reg 1#5 := by rw [hs8_eq, cpuStep_bne2]; rw [ite_eq_left hne]; exact hs7_ra
      have hs8_sp : s8.reg 2#5 = e.cpu.reg 2#5 := by rw [hs8_eq, cpuStep_bne2]; rw [ite_eq_left hne]; exact hs7_sp
      have hs8_pres : ∀ r ∈ lp64dPreservedRegs, s8.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
        intro r hr; rw [hs8_eq, cpuStep_bne2]; rw [ite_eq_left hne]; exact hs7_pres r hr
      obtain ⟨m9, m10, s9, f, hm9, hs9_eq, hm10, hf_eq, hag9, hag10, hf_mem, hf_a0, hs9_sp, hret⟩ :=
        step_gloas_err_tail e hwin hba himg_s0 himgR' hpad hadm.raEven m8 s8 hag8 hb8
          hs8_pc hs8_mem hs8_ra hs8_sp hs8_pres
      let evs : List Event :=
        [⟨e.cpu.pc, e.cpu.reg 2#5, dataAccessesAt e.cpu i_ld_eg, none⟩,
         ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 i_ld_con, none⟩,
         ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 i_cli3, none⟩,
         ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 i_mulhu_3e, none⟩,
         ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 i_bne1, none⟩,
         ⟨s5.pc, s5.reg 2#5, dataAccessesAt s5 i_mul_3e, none⟩,
         ⟨s6.pc, s6.reg 2#5, dataAccessesAt s6 i_mulhu_3ec, none⟩,
         ⟨s7.pc, s7.reg 2#5, dataAccessesAt s7 i_bne2, none⟩,
         ⟨s8.pc, s8.reg 2#5, dataAccessesAt s8 i_li4, none⟩,
         ⟨s9.pc, s9.reg 2#5, dataAccessesAt s9 i_jr, none⟩]
      have hwalk : SailWalk e.canRead e.sail e.cpu m10 f evs :=
        .step rfl hm1 hs1_eq hag1
          (.step rfl hm2 hs2_eq hag2
            (.step rfl hm3 hs3_eq hag3
              (.step rfl hm4 hs4_eq hag4
                (.step rfl hm5 hs5_eq hag5
                  (.step rfl hm6 hs6_eq hag6
                    (.step rfl hm7 hs7_eq hag7
                      (.step rfl hm8 hs8_eq hag8
                        (.step rfl hm9 hs9_eq hag9
                          (.last rfl hm10 hf_eq hag10)))))))))
      have hsp_val : specVal m a = none := by simp [specVal, hgloas, gloasSpec, hc1, hc2]
      have hreads_in : ∀ p ∈ Contract.dataBytes e false evs, spec.readable m a p := by
        intro p hp
        simp [Contract.dataBytes, evs, dataAccessesAt, DataAccess.addresses] at hp
        rcases hp with ⟨⟨j, hj, rfl⟩, _⟩ | ⟨⟨j, hj, rfl⟩, _⟩
        · exact heg_in j hj
        · rw [hs1_a0, ← ha0]; exact hcon_in j hj
      have hwrites_in : ∀ p ∈ Contract.dataBytes e true evs, spec.writable m a p := by
        intro p hp; simp [Contract.dataBytes, evs, dataAccessesAt] at hp
      have hproj : Contract.project e f evs =
          { status := Status.INVALID_OVERFLOW, after := f.mem, reads := Contract.dataBytes e false evs,
            writes := Contract.dataBytes e true evs, calls := [], effects := [], stack := 0, steps := evs.length } := by
        have hst : (f.reg 10).toNat = Status.INVALID_OVERFLOW := by change (f.reg 10#5).toNat = 4; rw [hf_a0]; rfl
        have hcl : Contract.calls e evs = [] := by simp [Contract.calls, evs]
        have hsk : Contract.stackUse e evs = 0 := by
          simp [Contract.stackUse, evs, hs1_sp, hs2_sp, hs3_sp, hs4_sp, hs5_sp, hs6_sp, hs7_sp, hs8_sp, hs9_sp]
          have hlt := (e.cpu.reg 2#5).isLt; omega
        dsimp only [Contract.project]; rw [hst, hcl, hsk]
      exact ⟨⟨m10, f⟩, evs, hwalk, by rw [hsp_val]; exact hproj, fun v hv => by simp [hsp_val] at hv,
        fun _ p => by rw [hf_mem, hmem0], fun p _ => by rw [hf_mem, hmem0],
        hreads_in, hwrites_in, hret, by simp [evs],
        by simp [List.length, evs, hc1, hc2],
        by simp [Contract.dataBytes, evs, dataAccessesAt, hc1, hc2, ha0, hs1_a0,
             addr_add_nat a.config 1368 (by unfold Fits CONFIG_CHURN_LIMIT_QUOTIENT_GLOAS at heg_fit; omega),
             addr_add_nat a.config 1376 (by unfold Fits CONFIG_CONSOLIDATION_CHURN_LIMIT_QUOTIENT at hcon_fit; omega)],
        by simp [hsp_val, Contract.dataBytes, evs, dataAccessesAt]⟩
    · have hnot2 : ¬ (s7.reg 5#5 ≠ 0#64) := fun hne => hne (h2_iff.mpr hc2)
      have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 0x1e := by
        rw [hs8_eq, cpuStep_bne2]; rw [ite_eq_right hnot2, cpuAdvance_pc, hs7_pc, BitVec.add_assoc]; rfl
      have hs8_mem : s8.mem = e.cpu.mem := by rw [hs8_eq, cpuStep_bne2]; rw [ite_eq_right hnot2, cpuAdvance_mem, hs7_mem]
      have hs8_a0 : s8.reg 10#5 = addr a.config := by rw [hs8_eq, cpuStep_bne2]; rw [ite_eq_right hnot2]; exact hs7_a0
      have hs8_a1 : s8.reg 11#5 = addr a.out := by rw [hs8_eq, cpuStep_bne2]; rw [ite_eq_right hnot2]; exact hs7_a1
      have hs8_a3 : s8.reg 13#5 = BitVec.ofNat 64 (3 * churnGloasAt m a) := by
        rw [hs8_eq, cpuStep_bne2]; rw [ite_eq_right hnot2]; exact hs7_a3
      have hs8_a4 : s8.reg 14#5 = BitVec.ofNat 64 (consolidationChurnAt m a) := by
        rw [hs8_eq, cpuStep_bne2]; rw [ite_eq_right hnot2]; exact hs7_a4
      have hs8_ra : s8.reg 1#5 = e.cpu.reg 1#5 := by rw [hs8_eq, cpuStep_bne2]; rw [ite_eq_right hnot2]; exact hs7_ra
      have hs8_sp : s8.reg 2#5 = e.cpu.reg 2#5 := by rw [hs8_eq, cpuStep_bne2]; rw [ite_eq_right hnot2]; exact hs7_sp
      have hs8_pres : ∀ r ∈ lp64dPreservedRegs, s8.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
        intro r hr; rw [hs8_eq, cpuStep_bne2]; rw [ite_eq_right hnot2]; exact hs7_pres r hr
      -- Step 8 (0x1e): mul t0, a3, a4
      obtain ⟨m9, hm9, hb9, hag9⟩ := step_base_gpr true m8 s8 e.base 0x1e (by simp [forkTextBytes]) (by decide)
        0x02e682b3#32 lw1_1e (by decide) i_mul_3ec (dec_mul_3ec m8 hb8)
        5#5 (BitVec.ofNat 64 (((s8.reg 13#5).toNat * (s8.reg 14#5).toNat) % 2 ^ 64))
        (by simpa [i_mul_3ec, mult_signed_low] using exec_MUL_run (setNextPC m8 (cpuAdvance s8 4).pc) s8 (hag8.regs.next _) 14#5 13#5 5#5 { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed })
        hag8 hb8 hwin hba (hs8_mem ▸ himg_s0) himgR' hpad hs8_pc (cpuStep_mul_3ec s8)
      obtain ⟨s9, hs9_eq⟩ : ∃ s9 : CPU, s9 = cpuStep s8 i_mul_3ec := ⟨_, rfl⟩
      rw [← hs9_eq] at hag9
      have hs9_pc : s9.pc = e.base + BitVec.ofNat 64 0x22 := by
        rw [hs9_eq, cpuStep_mul_3ec, cpuPut_pc, cpuAdvance_pc, hs8_pc, BitVec.add_assoc]; rfl
      have hs9_mem : s9.mem = e.cpu.mem := by rw [hs9_eq, cpuStep_mul_3ec, cpuPut_mem, cpuAdvance_mem, hs8_mem]
      have hs9_a0 : s9.reg 10#5 = addr a.config := by rw [hs9_eq, cpuStep_mul_3ec, cpuPut_reg]; simp [hs8_a0]
      have hs9_a1 : s9.reg 11#5 = addr a.out := by rw [hs9_eq, cpuStep_mul_3ec, cpuPut_reg]; simp [hs8_a1]
      have hs9_a3 : s9.reg 13#5 = BitVec.ofNat 64 (3 * churnGloasAt m a) := by rw [hs9_eq, cpuStep_mul_3ec, cpuPut_reg]; simp [hs8_a3]
      have hs9_a4 : s9.reg 14#5 = BitVec.ofNat 64 (consolidationChurnAt m a) := by rw [hs9_eq, cpuStep_mul_3ec, cpuPut_reg]; simp [hs8_a4]
      have hs9_t0 : s9.reg 5#5 = BitVec.ofNat 64 ((3 * churnGloasAt m a) * consolidationChurnAt m a) := by
        rw [hs9_eq, cpuStep_mul_3ec, cpuPut_reg]; simp [hs8_a3, hs8_a4]
        rw [Nat.mod_eq_of_lt hc2]
      have hs9_ra : s9.reg 1#5 = e.cpu.reg 1#5 := by rw [hs9_eq, cpuStep_mul_3ec, cpuPut_reg]; simp [hs8_ra]
      have hs9_sp : s9.reg 2#5 = e.cpu.reg 2#5 := by rw [hs9_eq, cpuStep_mul_3ec, cpuPut_reg]; simp [hs8_sp]
      have hs9_pres : ∀ r ∈ lp64dPreservedRegs, s9.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
        intro r hr; rw [hs9_eq, cpuStep_mul_3ec, cpuPut_reg]
        have hne : BitVec.ofNat 5 r ≠ 5#5 := by
          simp [lp64dPreservedRegs] at hr; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        have hne0 : BitVec.ofNat 5 r ≠ 0#5 := by
          simp [lp64dPreservedRegs] at hr; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        simp [hne, hne0, hs8_pres r hr]
      -- Step 9 (0x22): add t1, a4, a4
      obtain ⟨m10, hm10, hb10, hag10⟩ := step_base_gpr true m9 s9 e.base 0x22 (by simp [forkTextBytes]) (by decide)
        0x00e70333#32 lw1_22 (by decide) i_add_2c (dec_add_2c m9 hb9)
        6#5 (s9.reg 14#5 + s9.reg 14#5)
        (by simpa [i_add_2c] using exec_RTYPE (setNextPC m9 (cpuAdvance s9 4).pc) s9 (hag9.regs.next _) 14#5 14#5 6#5 .ADD)
        hag9 hb9 hwin hba (hs9_mem ▸ himg_s0) himgR' hpad hs9_pc (cpuStep_add_2c s9)
      obtain ⟨s10, hs10_eq⟩ : ∃ s10 : CPU, s10 = cpuStep s9 i_add_2c := ⟨_, rfl⟩
      rw [← hs10_eq] at hag10
      have hs10_pc : s10.pc = e.base + BitVec.ofNat 64 0x26 := by
        rw [hs10_eq, cpuStep_add_2c, cpuPut_pc, cpuAdvance_pc, hs9_pc, BitVec.add_assoc]; rfl
      have hs10_mem : s10.mem = e.cpu.mem := by rw [hs10_eq, cpuStep_add_2c, cpuPut_mem, cpuAdvance_mem, hs9_mem]
      have hs10_a0 : s10.reg 10#5 = addr a.config := by rw [hs10_eq, cpuStep_add_2c, cpuPut_reg]; simp [hs9_a0]
      have hs10_a1 : s10.reg 11#5 = addr a.out := by rw [hs10_eq, cpuStep_add_2c, cpuPut_reg]; simp [hs9_a1]
      have hs10_a3 : s10.reg 13#5 = BitVec.ofNat 64 (3 * churnGloasAt m a) := by rw [hs10_eq, cpuStep_add_2c, cpuPut_reg]; simp [hs9_a3]
      have hs10_a4 : s10.reg 14#5 = BitVec.ofNat 64 (consolidationChurnAt m a) := by rw [hs10_eq, cpuStep_add_2c, cpuPut_reg]; simp [hs9_a4]
      have hs10_t0 : s10.reg 5#5 = BitVec.ofNat 64 ((3 * churnGloasAt m a) * consolidationChurnAt m a) := by rw [hs10_eq, cpuStep_add_2c, cpuPut_reg]; simp [hs9_t0]
      have hs10_t1 : s10.reg 6#5 = BitVec.ofNat 64 (consolidationChurnAt m a) + BitVec.ofNat 64 (consolidationChurnAt m a) := by
        rw [hs10_eq, cpuStep_add_2c, cpuPut_reg]; simp [hs9_a4]
      have hs10_ra : s10.reg 1#5 = e.cpu.reg 1#5 := by rw [hs10_eq, cpuStep_add_2c, cpuPut_reg]; simp [hs9_ra]
      have hs10_sp : s10.reg 2#5 = e.cpu.reg 2#5 := by rw [hs10_eq, cpuStep_add_2c, cpuPut_reg]; simp [hs9_sp]
      have hs10_pres : ∀ r ∈ lp64dPreservedRegs, s10.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
        intro r hr; rw [hs10_eq, cpuStep_add_2c, cpuPut_reg]
        have hne : BitVec.ofNat 5 r ≠ 6#5 := by
          simp [lp64dPreservedRegs] at hr; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        have hne0 : BitVec.ofNat 5 r ≠ 0#5 := by
          simp [lp64dPreservedRegs] at hr; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        simp [hne, hne0, hs9_pres r hr]
      -- Step 10 (0x26): bltu t1, a4, +40 (target 0x4e)
      obtain ⟨m11, hm11, hb11, hag11⟩ := step_base_branch true m10 s10 e.base 0x26 (by simp [forkTextBytes]) (by decide)
        0x02e36463#32 lw1_26 (by decide) i_bltu_2c (dec_bltu_2c m10 hb10)
        (decide ((s10.reg 6#5).toNat < (s10.reg 14#5).toNat)) (s10.pc + 40#64)
        (by
          have hbd := (hb10.of_system (SystemRegistersAgree.setNextPC m10 (cpuAdvance s10 4).pc)).bare
          have hrg := hag10.regs.next (cpuAdvance s10 4).pc
          have hhal : Sail.BitVec.access (s10.pc + (40#13 : BitVec 13).signExtend 64) 0 = 0#1 := by
            have heven : (40#13 : BitVec 13).signExtend 64 = 40#64 := by decide
            rw [heven]
            change BitVec.ofBool ((s10.pc + 40#64).getLsbD 0) = 0#1
            have hpc2 : s10.pc.toNat % 2 = 0 := by rw [hs10_pc]; exact pc_mod2 true e.base hba hwin 0x26 (by simp [forkTextBytes]) (by decide)
            have hm2 : (BitVec.toNat s10.pc + 40) % 2 ≠ 1 := by omega
            simp [BitVec.getLsbD, hm2]
          have hexec := exec_BLTU (setNextPC m10 (cpuAdvance s10 4).pc) s10 hrg hbd 40#13 14#5 6#5 hhal
          have himm : (40#13 : BitVec 13).signExtend 64 = 40#64 := by decide
          rw [himm] at hexec
          by_cases hlt : (s10.reg 6#5).toNat < (s10.reg 14#5).toNat
          · rw [ite_eq_left (by simp [hlt])]; rw [ite_eq_left hlt] at hexec; exact hexec
          · rw [ite_eq_right (by simp [hlt])]; rw [ite_eq_right hlt] at hexec; exact hexec)
        hag10 hb10 hwin hba (hs10_mem ▸ himg_s0) himgR' hpad hs10_pc
        (by dsimp only [cpuStep]; by_cases hlt : (s10.reg 6#5).toNat < (s10.reg 14#5).toNat <;> simp [hlt])
      obtain ⟨s11, hs11_eq⟩ : ∃ s11 : CPU, s11 = cpuStep s10 i_bltu_2c := ⟨_, rfl⟩
      rw [← hs11_eq] at hag11
      have hcon_lt : consolidationChurnAt m a < 2 ^ 64 := SailData.Mem.u64At_lt m _
      have h3_iff : (s10.reg 6#5).toNat < (s10.reg 14#5).toNat ↔ 2 ^ 64 ≤ 2 * consolidationChurnAt m a := by
        rw [hs10_t1, hs10_a4, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcon_lt]
        have := add_wrap_lt_iff (consolidationChurnAt m a) (consolidationChurnAt m a) hcon_lt hcon_lt
        omega
      by_cases hc3 : 2 * consolidationChurnAt m a < 2 ^ 64
      rotate_left
      · have htak : (s10.reg 6#5).toNat < (s10.reg 14#5).toNat := h3_iff.mpr (by omega)
        have hs11_pc : s11.pc = e.base + BitVec.ofNat 64 0x4e := by
          rw [hs11_eq, cpuStep_bltu_2c]; rw [ite_eq_left htak, hs10_pc, BitVec.add_assoc]; rfl
        have hs11_mem : s11.mem = e.cpu.mem := by rw [hs11_eq, cpuStep_bltu_2c]; rw [ite_eq_left htak]; exact hs10_mem
        have hs11_ra : s11.reg 1#5 = e.cpu.reg 1#5 := by rw [hs11_eq, cpuStep_bltu_2c]; rw [ite_eq_left htak]; exact hs10_ra
        have hs11_sp : s11.reg 2#5 = e.cpu.reg 2#5 := by rw [hs11_eq, cpuStep_bltu_2c]; rw [ite_eq_left htak]; exact hs10_sp
        have hs11_pres : ∀ r ∈ lp64dPreservedRegs, s11.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
          intro r hr; rw [hs11_eq, cpuStep_bltu_2c]; rw [ite_eq_left htak]; exact hs10_pres r hr
        obtain ⟨m12, m13, s12, f, hm12, hs12_eq, hm13, hf_eq, hag12, hag13, hf_mem, hf_a0, hs12_sp, hret⟩ :=
          step_gloas_err_tail e hwin hba himg_s0 himgR' hpad hadm.raEven m11 s11 hag11 hb11
            hs11_pc hs11_mem hs11_ra hs11_sp hs11_pres
        let evs : List Event :=
          [⟨e.cpu.pc, e.cpu.reg 2#5, dataAccessesAt e.cpu i_ld_eg, none⟩,
           ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 i_ld_con, none⟩,
           ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 i_cli3, none⟩,
           ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 i_mulhu_3e, none⟩,
           ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 i_bne1, none⟩,
           ⟨s5.pc, s5.reg 2#5, dataAccessesAt s5 i_mul_3e, none⟩,
           ⟨s6.pc, s6.reg 2#5, dataAccessesAt s6 i_mulhu_3ec, none⟩,
           ⟨s7.pc, s7.reg 2#5, dataAccessesAt s7 i_bne2, none⟩,
           ⟨s8.pc, s8.reg 2#5, dataAccessesAt s8 i_mul_3ec, none⟩,
           ⟨s9.pc, s9.reg 2#5, dataAccessesAt s9 i_add_2c, none⟩,
           ⟨s10.pc, s10.reg 2#5, dataAccessesAt s10 i_bltu_2c, none⟩,
           ⟨s11.pc, s11.reg 2#5, dataAccessesAt s11 i_li4, none⟩,
           ⟨s12.pc, s12.reg 2#5, dataAccessesAt s12 i_jr, none⟩]
        have hwalk : SailWalk e.canRead e.sail e.cpu m13 f evs :=
          .step rfl hm1 hs1_eq hag1
            (.step rfl hm2 hs2_eq hag2
              (.step rfl hm3 hs3_eq hag3
                (.step rfl hm4 hs4_eq hag4
                  (.step rfl hm5 hs5_eq hag5
                    (.step rfl hm6 hs6_eq hag6
                      (.step rfl hm7 hs7_eq hag7
                        (.step rfl hm8 hs8_eq hag8
                          (.step rfl hm9 hs9_eq hag9
                            (.step rfl hm10 hs10_eq hag10
                              (.step rfl hm11 hs11_eq hag11
                                (.step rfl hm12 hs12_eq hag12
                                  (.last rfl hm13 hf_eq hag13))))))))))))
        have hsp_val : specVal m a = none := by simp [specVal, hgloas, gloasSpec, hc1, hc2, hc3]
        have hreads_in : ∀ p ∈ Contract.dataBytes e false evs, spec.readable m a p := by
          intro p hp
          simp [Contract.dataBytes, evs, dataAccessesAt, DataAccess.addresses] at hp
          rcases hp with ⟨⟨j, hj, rfl⟩, _⟩ | ⟨⟨j, hj, rfl⟩, _⟩
          · exact heg_in j hj
          · rw [hs1_a0, ← ha0]; exact hcon_in j hj
        have hwrites_in : ∀ p ∈ Contract.dataBytes e true evs, spec.writable m a p := by
          intro p hp; simp [Contract.dataBytes, evs, dataAccessesAt] at hp
        have hproj : Contract.project e f evs =
            { status := Status.INVALID_OVERFLOW, after := f.mem, reads := Contract.dataBytes e false evs,
              writes := Contract.dataBytes e true evs, calls := [], effects := [], stack := 0, steps := evs.length } := by
          have hst : (f.reg 10).toNat = Status.INVALID_OVERFLOW := by change (f.reg 10#5).toNat = 4; rw [hf_a0]; rfl
          have hcl : Contract.calls e evs = [] := by simp [Contract.calls, evs]
          have hsk : Contract.stackUse e evs = 0 := by
            simp [Contract.stackUse, evs, hs1_sp, hs2_sp, hs3_sp, hs4_sp, hs5_sp, hs6_sp, hs7_sp, hs8_sp, hs9_sp, hs10_sp, hs11_sp, hs12_sp]
            have hlt := (e.cpu.reg 2#5).isLt; omega
          dsimp only [Contract.project]; rw [hst, hcl, hsk]
        exact ⟨⟨m13, f⟩, evs, hwalk, by rw [hsp_val]; exact hproj, fun v hv => by simp [hsp_val] at hv,
          fun _ p => by rw [hf_mem, hmem0], fun p _ => by rw [hf_mem, hmem0],
          hreads_in, hwrites_in, hret, by simp [evs],
          by simp [List.length, evs, hc1, hc2, hc3],
          by simp [Contract.dataBytes, evs, dataAccessesAt, hc1, hc2, hc3, ha0, hs1_a0,
               addr_add_nat a.config 1368 (by unfold Fits CONFIG_CHURN_LIMIT_QUOTIENT_GLOAS at heg_fit; omega),
               addr_add_nat a.config 1376 (by unfold Fits CONFIG_CONSOLIDATION_CHURN_LIMIT_QUOTIENT at hcon_fit; omega)],
          by simp [hsp_val, Contract.dataBytes, evs, dataAccessesAt]⟩
      · have hnot3 : ¬ ((s10.reg 6#5).toNat < (s10.reg 14#5).toNat) := by rw [h3_iff]; omega
        have hs11_pc : s11.pc = e.base + BitVec.ofNat 64 0x2a := by
          rw [hs11_eq, cpuStep_bltu_2c]; rw [ite_eq_right hnot3, cpuAdvance_pc, hs10_pc, BitVec.add_assoc]; rfl
        have hs11_mem : s11.mem = e.cpu.mem := by rw [hs11_eq, cpuStep_bltu_2c]; rw [ite_eq_right hnot3, cpuAdvance_mem, hs10_mem]
        have hs11_a0 : s11.reg 10#5 = addr a.config := by rw [hs11_eq, cpuStep_bltu_2c]; rw [ite_eq_right hnot3]; exact hs10_a0
        have hs11_a1 : s11.reg 11#5 = addr a.out := by rw [hs11_eq, cpuStep_bltu_2c]; rw [ite_eq_right hnot3]; exact hs10_a1
        have hs11_a3 : s11.reg 13#5 = BitVec.ofNat 64 (3 * churnGloasAt m a) := by rw [hs11_eq, cpuStep_bltu_2c]; rw [ite_eq_right hnot3]; exact hs10_a3
        have hs11_t0 : s11.reg 5#5 = BitVec.ofNat 64 ((3 * churnGloasAt m a) * consolidationChurnAt m a) := by
          rw [hs11_eq, cpuStep_bltu_2c]; rw [ite_eq_right hnot3]; exact hs10_t0
        have hs11_t1 : s11.reg 6#5 = BitVec.ofNat 64 (2 * consolidationChurnAt m a) := by
          rw [hs11_eq, cpuStep_bltu_2c, ite_eq_right hnot3]
          change s10.reg 6#5 = _
          rw [hs10_t1]; apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt hcon_lt, Nat.two_mul, Nat.mod_eq_of_lt (by omega)]
        have hs11_ra : s11.reg 1#5 = e.cpu.reg 1#5 := by rw [hs11_eq, cpuStep_bltu_2c]; rw [ite_eq_right hnot3]; exact hs10_ra
        have hs11_sp : s11.reg 2#5 = e.cpu.reg 2#5 := by rw [hs11_eq, cpuStep_bltu_2c]; rw [ite_eq_right hnot3]; exact hs10_sp
        have hs11_pres : ∀ r ∈ lp64dPreservedRegs, s11.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
          intro r hr; rw [hs11_eq, cpuStep_bltu_2c]; rw [ite_eq_right hnot3]; exact hs10_pres r hr
        -- Step 11 (0x2a): add t2, t1, a3
        obtain ⟨m12, hm12, hb12, hag12⟩ := step_base_gpr true m11 s11 e.base 0x2a (by simp [forkTextBytes]) (by decide)
          0x00d303b3#32 lw1_2a (by decide) i_add_den (dec_add_den m11 hb11)
          7#5 (s11.reg 6#5 + s11.reg 13#5)
          (by simpa [i_add_den] using exec_RTYPE (setNextPC m11 (cpuAdvance s11 4).pc) s11 (hag11.regs.next _) 13#5 6#5 7#5 .ADD)
          hag11 hb11 hwin hba (hs11_mem ▸ himg_s0) himgR' hpad hs11_pc (cpuStep_add_den s11)
        obtain ⟨s12, hs12_eq⟩ : ∃ s12 : CPU, s12 = cpuStep s11 i_add_den := ⟨_, rfl⟩
        rw [← hs12_eq] at hag12
        have hs12_pc : s12.pc = e.base + BitVec.ofNat 64 0x2e := by
          rw [hs12_eq, cpuStep_add_den, cpuPut_pc, cpuAdvance_pc, hs11_pc, BitVec.add_assoc]; rfl
        have hs12_mem : s12.mem = e.cpu.mem := by rw [hs12_eq, cpuStep_add_den, cpuPut_mem, cpuAdvance_mem, hs11_mem]
        have hs12_a0 : s12.reg 10#5 = addr a.config := by rw [hs12_eq, cpuStep_add_den, cpuPut_reg]; simp [hs11_a0]
        have hs12_a1 : s12.reg 11#5 = addr a.out := by rw [hs12_eq, cpuStep_add_den, cpuPut_reg]; simp [hs11_a1]
        have hs12_t0 : s12.reg 5#5 = BitVec.ofNat 64 ((3 * churnGloasAt m a) * consolidationChurnAt m a) := by rw [hs12_eq, cpuStep_add_den, cpuPut_reg]; simp [hs11_t0]
        have hs12_t1 : s12.reg 6#5 = BitVec.ofNat 64 (2 * consolidationChurnAt m a) := by rw [hs12_eq, cpuStep_add_den, cpuPut_reg]; simp [hs11_t1]
        have hs12_t2 : s12.reg 7#5 = BitVec.ofNat 64 (2 * consolidationChurnAt m a) + BitVec.ofNat 64 (3 * churnGloasAt m a) := by
          rw [hs12_eq, cpuStep_add_den, cpuPut_reg]; simp [hs11_t1, hs11_a3]
        have hs12_ra : s12.reg 1#5 = e.cpu.reg 1#5 := by rw [hs12_eq, cpuStep_add_den, cpuPut_reg]; simp [hs11_ra]
        have hs12_sp : s12.reg 2#5 = e.cpu.reg 2#5 := by rw [hs12_eq, cpuStep_add_den, cpuPut_reg]; simp [hs11_sp]
        have hs12_pres : ∀ r ∈ lp64dPreservedRegs, s12.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
          intro r hr; rw [hs12_eq, cpuStep_add_den, cpuPut_reg]
          have hne : BitVec.ofNat 5 r ≠ 7#5 := by
            simp [lp64dPreservedRegs] at hr; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          have hne0 : BitVec.ofNat 5 r ≠ 0#5 := by
            simp [lp64dPreservedRegs] at hr; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          simp [hne, hne0, hs11_pres r hr]
        -- Step 12 (0x2e): bltu t2, t1, +32 (target 0x4e)
        obtain ⟨m13, hm13, hb13, hag13⟩ := step_base_branch true m12 s12 e.base 0x2e (by simp [forkTextBytes]) (by decide)
          0x0263e063#32 lw1_2e (by decide) i_bltu_den (dec_bltu_den m12 hb12)
          (decide ((s12.reg 7#5).toNat < (s12.reg 6#5).toNat)) (s12.pc + 32#64)
          (by
            have hbd := (hb12.of_system (SystemRegistersAgree.setNextPC m12 (cpuAdvance s12 4).pc)).bare
            have hrg := hag12.regs.next (cpuAdvance s12 4).pc
            have hhal : Sail.BitVec.access (s12.pc + (32#13 : BitVec 13).signExtend 64) 0 = 0#1 := by
              have heven : (32#13 : BitVec 13).signExtend 64 = 32#64 := by decide
              rw [heven]
              change BitVec.ofBool ((s12.pc + 32#64).getLsbD 0) = 0#1
              have hpc2 : s12.pc.toNat % 2 = 0 := by rw [hs12_pc]; exact pc_mod2 true e.base hba hwin 0x2e (by simp [forkTextBytes]) (by decide)
              have hm2 : (BitVec.toNat s12.pc + 32) % 2 ≠ 1 := by omega
              simp [BitVec.getLsbD, hm2]
            have hexec := exec_BLTU (setNextPC m12 (cpuAdvance s12 4).pc) s12 hrg hbd 32#13 6#5 7#5 hhal
            have himm : (32#13 : BitVec 13).signExtend 64 = 32#64 := by decide
            rw [himm] at hexec
            by_cases hlt : (s12.reg 7#5).toNat < (s12.reg 6#5).toNat
            · rw [ite_eq_left (by simp [hlt])]; rw [ite_eq_left hlt] at hexec; exact hexec
            · rw [ite_eq_right (by simp [hlt])]; rw [ite_eq_right hlt] at hexec; exact hexec)
          hag12 hb12 hwin hba (hs12_mem ▸ himg_s0) himgR' hpad hs12_pc
          (by dsimp only [cpuStep]; by_cases hlt : (s12.reg 7#5).toNat < (s12.reg 6#5).toNat <;> simp [hlt])
        obtain ⟨s13, hs13_eq⟩ : ∃ s13 : CPU, s13 = cpuStep s12 i_bltu_den := ⟨_, rfl⟩
        rw [← hs13_eq] at hag13
        have h4_iff : (s12.reg 7#5).toNat < (s12.reg 6#5).toNat ↔
            2 ^ 64 ≤ 2 * consolidationChurnAt m a + 3 * churnGloasAt m a := by
          rw [hs12_t2, hs12_t1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc3]
          exact add_wrap_lt_iff (2 * consolidationChurnAt m a) (3 * churnGloasAt m a) hc3 hc1
        by_cases hc4 : 2 * consolidationChurnAt m a + 3 * churnGloasAt m a < 2 ^ 64
        rotate_left
        · have htak : (s12.reg 7#5).toNat < (s12.reg 6#5).toNat := h4_iff.mpr (by omega)
          have hs13_pc : s13.pc = e.base + BitVec.ofNat 64 0x4e := by
            rw [hs13_eq, cpuStep_bltu_den]; rw [ite_eq_left htak, hs12_pc, BitVec.add_assoc]; rfl
          have hs13_mem : s13.mem = e.cpu.mem := by rw [hs13_eq, cpuStep_bltu_den]; rw [ite_eq_left htak]; exact hs12_mem
          have hs13_ra : s13.reg 1#5 = e.cpu.reg 1#5 := by rw [hs13_eq, cpuStep_bltu_den]; rw [ite_eq_left htak]; exact hs12_ra
          have hs13_sp : s13.reg 2#5 = e.cpu.reg 2#5 := by rw [hs13_eq, cpuStep_bltu_den]; rw [ite_eq_left htak]; exact hs12_sp
          have hs13_pres : ∀ r ∈ lp64dPreservedRegs, s13.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
            intro r hr; rw [hs13_eq, cpuStep_bltu_den]; rw [ite_eq_left htak]; exact hs12_pres r hr
          obtain ⟨m14, m15, s14, f, hm14, hs14_eq, hm15, hf_eq, hag14, hag15, hf_mem, hf_a0, hs14_sp, hret⟩ :=
            step_gloas_err_tail e hwin hba himg_s0 himgR' hpad hadm.raEven m13 s13 hag13 hb13
              hs13_pc hs13_mem hs13_ra hs13_sp hs13_pres
          let evs : List Event :=
            [⟨e.cpu.pc, e.cpu.reg 2#5, dataAccessesAt e.cpu i_ld_eg, none⟩,
             ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 i_ld_con, none⟩,
             ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 i_cli3, none⟩,
             ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 i_mulhu_3e, none⟩,
             ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 i_bne1, none⟩,
             ⟨s5.pc, s5.reg 2#5, dataAccessesAt s5 i_mul_3e, none⟩,
             ⟨s6.pc, s6.reg 2#5, dataAccessesAt s6 i_mulhu_3ec, none⟩,
             ⟨s7.pc, s7.reg 2#5, dataAccessesAt s7 i_bne2, none⟩,
             ⟨s8.pc, s8.reg 2#5, dataAccessesAt s8 i_mul_3ec, none⟩,
             ⟨s9.pc, s9.reg 2#5, dataAccessesAt s9 i_add_2c, none⟩,
             ⟨s10.pc, s10.reg 2#5, dataAccessesAt s10 i_bltu_2c, none⟩,
             ⟨s11.pc, s11.reg 2#5, dataAccessesAt s11 i_add_den, none⟩,
             ⟨s12.pc, s12.reg 2#5, dataAccessesAt s12 i_bltu_den, none⟩,
             ⟨s13.pc, s13.reg 2#5, dataAccessesAt s13 i_li4, none⟩,
             ⟨s14.pc, s14.reg 2#5, dataAccessesAt s14 i_jr, none⟩]
          have hwalk : SailWalk e.canRead e.sail e.cpu m15 f evs :=
            .step rfl hm1 hs1_eq hag1
              (.step rfl hm2 hs2_eq hag2
                (.step rfl hm3 hs3_eq hag3
                  (.step rfl hm4 hs4_eq hag4
                    (.step rfl hm5 hs5_eq hag5
                      (.step rfl hm6 hs6_eq hag6
                        (.step rfl hm7 hs7_eq hag7
                          (.step rfl hm8 hs8_eq hag8
                            (.step rfl hm9 hs9_eq hag9
                              (.step rfl hm10 hs10_eq hag10
                                (.step rfl hm11 hs11_eq hag11
                                  (.step rfl hm12 hs12_eq hag12
                                    (.step rfl hm13 hs13_eq hag13
                                      (.step rfl hm14 hs14_eq hag14
                                        (.last rfl hm15 hf_eq hag15))))))))))))))
          have hsp_val : specVal m a = none := by simp [specVal, hgloas, gloasSpec, hc1, hc2, hc3, hc4]
          have hreads_in : ∀ p ∈ Contract.dataBytes e false evs, spec.readable m a p := by
            intro p hp
            simp [Contract.dataBytes, evs, dataAccessesAt, DataAccess.addresses] at hp
            rcases hp with ⟨⟨j, hj, rfl⟩, _⟩ | ⟨⟨j, hj, rfl⟩, _⟩
            · exact heg_in j hj
            · rw [hs1_a0, ← ha0]; exact hcon_in j hj
          have hwrites_in : ∀ p ∈ Contract.dataBytes e true evs, spec.writable m a p := by
            intro p hp; simp [Contract.dataBytes, evs, dataAccessesAt] at hp
          have hproj : Contract.project e f evs =
              { status := Status.INVALID_OVERFLOW, after := f.mem, reads := Contract.dataBytes e false evs,
                writes := Contract.dataBytes e true evs, calls := [], effects := [], stack := 0, steps := evs.length } := by
            have hst : (f.reg 10).toNat = Status.INVALID_OVERFLOW := by change (f.reg 10#5).toNat = 4; rw [hf_a0]; rfl
            have hcl : Contract.calls e evs = [] := by simp [Contract.calls, evs]
            have hsk : Contract.stackUse e evs = 0 := by
              simp [Contract.stackUse, evs, hs1_sp, hs2_sp, hs3_sp, hs4_sp, hs5_sp, hs6_sp, hs7_sp, hs8_sp, hs9_sp, hs10_sp, hs11_sp, hs12_sp, hs13_sp, hs14_sp]
              have hlt := (e.cpu.reg 2#5).isLt; omega
            dsimp only [Contract.project]; rw [hst, hcl, hsk]
          exact ⟨⟨m15, f⟩, evs, hwalk, by rw [hsp_val]; exact hproj, fun v hv => by simp [hsp_val] at hv,
            fun _ p => by rw [hf_mem, hmem0], fun p _ => by rw [hf_mem, hmem0],
            hreads_in, hwrites_in, hret, by simp [evs],
            by simp [List.length, evs, hc1, hc2, hc3, hc4],
            by simp [Contract.dataBytes, evs, dataAccessesAt, hc1, hc2, hc3, hc4, ha0, hs1_a0,
                 addr_add_nat a.config 1368 (by unfold Fits CONFIG_CHURN_LIMIT_QUOTIENT_GLOAS at heg_fit; omega),
                 addr_add_nat a.config 1376 (by unfold Fits CONFIG_CONSOLIDATION_CHURN_LIMIT_QUOTIENT at hcon_fit; omega)],
            by simp [hsp_val, Contract.dataBytes, evs, dataAccessesAt]⟩
        · have hnot4 : ¬ ((s12.reg 7#5).toNat < (s12.reg 6#5).toNat) := by rw [h4_iff]; omega
          have hs13_pc : s13.pc = e.base + BitVec.ofNat 64 0x32 := by
            rw [hs13_eq, cpuStep_bltu_den]; rw [ite_eq_right hnot4, cpuAdvance_pc, hs12_pc, BitVec.add_assoc]; rfl
          have hs13_mem : s13.mem = e.cpu.mem := by rw [hs13_eq, cpuStep_bltu_den]; rw [ite_eq_right hnot4, cpuAdvance_mem, hs12_mem]
          have hs13_a0 : s13.reg 10#5 = addr a.config := by rw [hs13_eq, cpuStep_bltu_den]; rw [ite_eq_right hnot4]; exact hs12_a0
          have hs13_a1 : s13.reg 11#5 = addr a.out := by rw [hs13_eq, cpuStep_bltu_den]; rw [ite_eq_right hnot4]; exact hs12_a1
          have hs13_t0 : s13.reg 5#5 = BitVec.ofNat 64 ((3 * churnGloasAt m a) * consolidationChurnAt m a) := by
            rw [hs13_eq, cpuStep_bltu_den]; rw [ite_eq_right hnot4]; exact hs12_t0
          have hs13_t2 : s13.reg 7#5 = BitVec.ofNat 64 (2 * consolidationChurnAt m a + 3 * churnGloasAt m a) := by
            rw [hs13_eq, cpuStep_bltu_den, ite_eq_right hnot4]
            change s12.reg 7#5 = _
            rw [hs12_t2]; apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt hc3, Nat.mod_eq_of_lt hc1, Nat.mod_eq_of_lt hc4]
          have hs13_ra : s13.reg 1#5 = e.cpu.reg 1#5 := by rw [hs13_eq, cpuStep_bltu_den]; rw [ite_eq_right hnot4]; exact hs12_ra
          have hs13_sp : s13.reg 2#5 = e.cpu.reg 2#5 := by rw [hs13_eq, cpuStep_bltu_den]; rw [ite_eq_right hnot4]; exact hs12_sp
          have hs13_pres : ∀ r ∈ lp64dPreservedRegs, s13.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
            intro r hr; rw [hs13_eq, cpuStep_bltu_den]; rw [ite_eq_right hnot4]; exact hs12_pres r hr
          -- Step 13 (0x32): beq t2, x0, +28 (target 0x4e)
          obtain ⟨m14, hm14, hb14, hag14⟩ := step_base_branch true m13 s13 e.base 0x32 (by simp [forkTextBytes]) (by decide)
            0x00038e63#32 lw1_32 (by decide) i_beq_den (dec_beq_den m13 hb13)
            (decide (s13.reg 7#5 = 0#64)) (s13.pc + 28#64)
            (by
              have hbd := hb13.of_system (SystemRegistersAgree.setNextPC m13 (cpuAdvance s13 4).pc)
              have hrg := hag13.regs.next (cpuAdvance s13 4).pc
              have hpc2 : s13.pc.toNat % 2 = 0 := by rw [hs13_pc]; exact pc_mod2 true e.base hba hwin 0x32 (by simp [forkTextBytes]) (by decide)
              have hexec := run_BTYPE_BEQ (setNextPC m13 (cpuAdvance s13 4).pc) s13 hrg hbd 7#5 0#5 28#13 (by decide) hpc2
              have h0 : s13.reg 0#5 = 0#64 := rfl
              have himm : (28#13 : BitVec 13).signExtend 64 = 28#64 := by decide
              rw [h0, himm] at hexec
              by_cases heq : s13.reg 7#5 = 0#64
              · rw [ite_eq_left (by simp [heq])]; rw [ite_eq_left heq] at hexec; exact hexec
              · rw [ite_eq_right (by simp [heq])]; rw [ite_eq_right heq] at hexec; exact hexec)
            hag13 hb13 hwin hba (hs13_mem ▸ himg_s0) himgR' hpad hs13_pc
            (by rw [cpuStep_beq_den]; by_cases heq : s13.reg 7#5 = 0#64 <;> simp [heq])
          obtain ⟨s14, hs14_eq⟩ : ∃ s14 : CPU, s14 = cpuStep s13 i_beq_den := ⟨_, rfl⟩
          rw [← hs14_eq] at hag14
          have h5_iff : s13.reg 7#5 = 0#64 ↔ 2 * consolidationChurnAt m a + 3 * churnGloasAt m a = 0 := by
            rw [hs13_t2]
            constructor
            · intro h
              have ht := congrArg BitVec.toNat h
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc4] at ht; exact ht
            · intro h; rw [h]
          by_cases hc5 : 2 * consolidationChurnAt m a + 3 * churnGloasAt m a = 0
          · have htak : s13.reg 7#5 = 0#64 := h5_iff.mpr hc5
            have hs14_pc : s14.pc = e.base + BitVec.ofNat 64 0x4e := by
              rw [hs14_eq, cpuStep_beq_den]; rw [ite_eq_left htak, hs13_pc, BitVec.add_assoc]; rfl
            have hs14_mem : s14.mem = e.cpu.mem := by rw [hs14_eq, cpuStep_beq_den]; rw [ite_eq_left htak]; exact hs13_mem
            have hs14_ra : s14.reg 1#5 = e.cpu.reg 1#5 := by rw [hs14_eq, cpuStep_beq_den]; rw [ite_eq_left htak]; exact hs13_ra
            have hs14_sp : s14.reg 2#5 = e.cpu.reg 2#5 := by rw [hs14_eq, cpuStep_beq_den]; rw [ite_eq_left htak]; exact hs13_sp
            have hs14_pres : ∀ r ∈ lp64dPreservedRegs, s14.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
              intro r hr; rw [hs14_eq, cpuStep_beq_den]; rw [ite_eq_left htak]; exact hs13_pres r hr
            obtain ⟨m15, m16, s15, f, hm15, hs15_eq, hm16, hf_eq, hag15, hag16, hf_mem, hf_a0, hs15_sp, hret⟩ :=
              step_gloas_err_tail e hwin hba himg_s0 himgR' hpad hadm.raEven m14 s14 hag14 hb14
                hs14_pc hs14_mem hs14_ra hs14_sp hs14_pres
            let evs : List Event :=
              [⟨e.cpu.pc, e.cpu.reg 2#5, dataAccessesAt e.cpu i_ld_eg, none⟩,
               ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 i_ld_con, none⟩,
               ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 i_cli3, none⟩,
               ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 i_mulhu_3e, none⟩,
               ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 i_bne1, none⟩,
               ⟨s5.pc, s5.reg 2#5, dataAccessesAt s5 i_mul_3e, none⟩,
               ⟨s6.pc, s6.reg 2#5, dataAccessesAt s6 i_mulhu_3ec, none⟩,
               ⟨s7.pc, s7.reg 2#5, dataAccessesAt s7 i_bne2, none⟩,
               ⟨s8.pc, s8.reg 2#5, dataAccessesAt s8 i_mul_3ec, none⟩,
               ⟨s9.pc, s9.reg 2#5, dataAccessesAt s9 i_add_2c, none⟩,
               ⟨s10.pc, s10.reg 2#5, dataAccessesAt s10 i_bltu_2c, none⟩,
               ⟨s11.pc, s11.reg 2#5, dataAccessesAt s11 i_add_den, none⟩,
               ⟨s12.pc, s12.reg 2#5, dataAccessesAt s12 i_bltu_den, none⟩,
               ⟨s13.pc, s13.reg 2#5, dataAccessesAt s13 i_beq_den, none⟩,
               ⟨s14.pc, s14.reg 2#5, dataAccessesAt s14 i_li4, none⟩,
               ⟨s15.pc, s15.reg 2#5, dataAccessesAt s15 i_jr, none⟩]
            have hwalk : SailWalk e.canRead e.sail e.cpu m16 f evs :=
              .step rfl hm1 hs1_eq hag1
                (.step rfl hm2 hs2_eq hag2
                  (.step rfl hm3 hs3_eq hag3
                    (.step rfl hm4 hs4_eq hag4
                      (.step rfl hm5 hs5_eq hag5
                        (.step rfl hm6 hs6_eq hag6
                          (.step rfl hm7 hs7_eq hag7
                            (.step rfl hm8 hs8_eq hag8
                              (.step rfl hm9 hs9_eq hag9
                                (.step rfl hm10 hs10_eq hag10
                                  (.step rfl hm11 hs11_eq hag11
                                    (.step rfl hm12 hs12_eq hag12
                                      (.step rfl hm13 hs13_eq hag13
                                        (.step rfl hm14 hs14_eq hag14
                                          (.step rfl hm15 hs15_eq hag15
                                            (.last rfl hm16 hf_eq hag16)))))))))))))))
            have hsp_val : specVal m a = none := by simp [specVal, hgloas, gloasSpec, hc1, hc2, hc3, hc5]
            have hreads_in : ∀ p ∈ Contract.dataBytes e false evs, spec.readable m a p := by
              intro p hp
              simp [Contract.dataBytes, evs, dataAccessesAt, DataAccess.addresses] at hp
              rcases hp with ⟨⟨j, hj, rfl⟩, _⟩ | ⟨⟨j, hj, rfl⟩, _⟩
              · exact heg_in j hj
              · rw [hs1_a0, ← ha0]; exact hcon_in j hj
            have hwrites_in : ∀ p ∈ Contract.dataBytes e true evs, spec.writable m a p := by
              intro p hp; simp [Contract.dataBytes, evs, dataAccessesAt] at hp
            have hproj : Contract.project e f evs =
                { status := Status.INVALID_OVERFLOW, after := f.mem, reads := Contract.dataBytes e false evs,
                  writes := Contract.dataBytes e true evs, calls := [], effects := [], stack := 0, steps := evs.length } := by
              have hst : (f.reg 10).toNat = Status.INVALID_OVERFLOW := by change (f.reg 10#5).toNat = 4; rw [hf_a0]; rfl
              have hcl : Contract.calls e evs = [] := by simp [Contract.calls, evs]
              have hsk : Contract.stackUse e evs = 0 := by
                simp [Contract.stackUse, evs, hs1_sp, hs2_sp, hs3_sp, hs4_sp, hs5_sp, hs6_sp, hs7_sp, hs8_sp, hs9_sp, hs10_sp, hs11_sp, hs12_sp, hs13_sp, hs14_sp, hs15_sp]
                have hlt := (e.cpu.reg 2#5).isLt; omega
              dsimp only [Contract.project]; rw [hst, hcl, hsk]
            exact ⟨⟨m16, f⟩, evs, hwalk, by rw [hsp_val]; exact hproj, fun v hv => by simp [hsp_val] at hv,
              fun _ p => by rw [hf_mem, hmem0], fun p _ => by rw [hf_mem, hmem0],
              hreads_in, hwrites_in, hret, by simp [evs],
              by simp [List.length, evs, hc1, hc2, hc3, hc5],
              by simp [Contract.dataBytes, evs, dataAccessesAt, hc1, hc2, hc3, hc5, ha0, hs1_a0,
                   addr_add_nat a.config 1368 (by unfold Fits CONFIG_CHURN_LIMIT_QUOTIENT_GLOAS at heg_fit; omega),
                   addr_add_nat a.config 1376 (by unfold Fits CONFIG_CONSOLIDATION_CHURN_LIMIT_QUOTIENT at hcon_fit; omega)],
              by simp [hsp_val, Contract.dataBytes, evs, dataAccessesAt]⟩
          · have hnot5 : s13.reg 7#5 ≠ 0#64 := fun h => hc5 (h5_iff.mp h)
            have hs14_pc : s14.pc = e.base + BitVec.ofNat 64 0x36 := by
              rw [hs14_eq, cpuStep_beq_den]; rw [ite_eq_right hnot5, cpuAdvance_pc, hs13_pc, BitVec.add_assoc]; rfl
            have hs14_mem : s14.mem = e.cpu.mem := by rw [hs14_eq, cpuStep_beq_den]; rw [ite_eq_right hnot5, cpuAdvance_mem, hs13_mem]
            have hs14_a0 : s14.reg 10#5 = addr a.config := by rw [hs14_eq, cpuStep_beq_den]; rw [ite_eq_right hnot5]; exact hs13_a0
            have hs14_a1 : s14.reg 11#5 = addr a.out := by rw [hs14_eq, cpuStep_beq_den]; rw [ite_eq_right hnot5]; exact hs13_a1
            have hs14_t0 : s14.reg 5#5 = BitVec.ofNat 64 ((3 * churnGloasAt m a) * consolidationChurnAt m a) := by
              rw [hs14_eq, cpuStep_beq_den]; rw [ite_eq_right hnot5]; exact hs13_t0
            have hs14_t2 : s14.reg 7#5 = BitVec.ofNat 64 (2 * consolidationChurnAt m a + 3 * churnGloasAt m a) := by
              rw [hs14_eq, cpuStep_beq_den]; rw [ite_eq_right hnot5]; exact hs13_t2
            have hs14_ra : s14.reg 1#5 = e.cpu.reg 1#5 := by rw [hs14_eq, cpuStep_beq_den]; rw [ite_eq_right hnot5]; exact hs13_ra
            have hs14_sp : s14.reg 2#5 = e.cpu.reg 2#5 := by rw [hs14_eq, cpuStep_beq_den]; rw [ite_eq_right hnot5]; exact hs13_sp
            have hs14_pres : ∀ r ∈ lp64dPreservedRegs, s14.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
              intro r hr; rw [hs14_eq, cpuStep_beq_den]; rw [ite_eq_right hnot5]; exact hs13_pres r hr
            -- Step 14 (0x36): divu t0, t0, t2
            have hs14_t2_nz : s14.reg 7#5 ≠ 0#64 := by rw [hs14_t2]; rw [← hs13_t2]; exact hnot5
            obtain ⟨m15, hm15, hb15, hag15⟩ := step_base_gpr true m14 s14 e.base 0x36 (by simp [forkTextBytes]) (by decide)
              0x0272d2b3#32 lw1_36 (by decide) i_divu (dec_divu m14 hb14)
              5#5 (BitVec.ofNat 64 ((s14.reg 5#5).toNat / (s14.reg 7#5).toNat))
              (exec_DIVU (setNextPC m14 (cpuAdvance s14 4).pc) s14 (hag14.regs.next _) 7#5 5#5 5#5 hs14_t2_nz)
              hag14 hb14 hwin hba (hs14_mem ▸ himg_s0) himgR' hpad hs14_pc (cpuStep_divu s14)
            obtain ⟨s15, hs15_eq⟩ : ∃ s15 : CPU, s15 = cpuStep s14 i_divu := ⟨_, rfl⟩
            rw [← hs15_eq] at hag15
            let qNat := ((3 * churnGloasAt m a) * consolidationChurnAt m a) /
              (2 * consolidationChurnAt m a + 3 * churnGloasAt m a)
            have hq_lt : qNat < 2 ^ 64 :=
              Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hc2
            have hs15_pc : s15.pc = e.base + BitVec.ofNat 64 0x3a := by
              rw [hs15_eq, cpuStep_divu, cpuPut_pc, cpuAdvance_pc, hs14_pc, BitVec.add_assoc]; rfl
            have hs15_mem : s15.mem = e.cpu.mem := by rw [hs15_eq, cpuStep_divu, cpuPut_mem, cpuAdvance_mem, hs14_mem]
            have hs15_a0 : s15.reg 10#5 = addr a.config := by rw [hs15_eq, cpuStep_divu, cpuPut_reg]; simp [hs14_a0]
            have hs15_a1 : s15.reg 11#5 = addr a.out := by rw [hs15_eq, cpuStep_divu, cpuPut_reg]; simp [hs14_a1]
            have hs15_t0 : s15.reg 5#5 = BitVec.ofNat 64 qNat := by
              rw [hs15_eq, cpuStep_divu, cpuPut_reg]
              simp [hs14_t0, hs14_t2, Nat.mod_eq_of_lt hc2, Nat.mod_eq_of_lt hc4]; rfl
            have hs15_ra : s15.reg 1#5 = e.cpu.reg 1#5 := by rw [hs15_eq, cpuStep_divu, cpuPut_reg]; simp [hs14_ra]
            have hs15_sp : s15.reg 2#5 = e.cpu.reg 2#5 := by rw [hs15_eq, cpuStep_divu, cpuPut_reg]; simp [hs14_sp]
            have hs15_pres : ∀ r ∈ lp64dPreservedRegs, s15.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
              intro r hr; rw [hs15_eq, cpuStep_divu, cpuPut_reg]
              have hne : BitVec.ofNat 5 r ≠ 5#5 := by
                simp [lp64dPreservedRegs] at hr; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
              have hne0 : BitVec.ofNat 5 r ≠ 0#5 := by
                simp [lp64dPreservedRegs] at hr; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
              simp [hne, hne0, hs14_pres r hr]
            -- Step 15 (0x3a): srli t0, t0, 1
            obtain ⟨m16, hm16, hb16, hag16⟩ := step_base_gpr true m15 s15 e.base 0x3a (by simp [forkTextBytes]) (by decide)
              0x0012d293#32 lw1_3a (by decide) i_srli1 (dec_srli1 m15 hb15)
              5#5 (s15.reg 5#5 >>> 1)
              (by simpa [i_srli1] using exec_SHIFTIOP (setNextPC m15 (cpuAdvance s15 4).pc) s15 (hag15.regs.next _) 1#6 5#5 5#5 .SRLI)
              hag15 hb15 hwin hba (hs15_mem ▸ himg_s0) himgR' hpad hs15_pc (cpuStep_srli1 s15)
            obtain ⟨s16, hs16_eq⟩ : ∃ s16 : CPU, s16 = cpuStep s15 i_srli1 := ⟨_, rfl⟩
            rw [← hs16_eq] at hag16
            have hq2_lt : qNat / 2 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hq_lt
            have hs16_pc : s16.pc = e.base + BitVec.ofNat 64 0x3e := by
              rw [hs16_eq, cpuStep_srli1, cpuPut_pc, cpuAdvance_pc, hs15_pc, BitVec.add_assoc]; rfl
            have hs16_mem : s16.mem = e.cpu.mem := by rw [hs16_eq, cpuStep_srli1, cpuPut_mem, cpuAdvance_mem, hs15_mem]
            have hs16_a0 : s16.reg 10#5 = addr a.config := by rw [hs16_eq, cpuStep_srli1, cpuPut_reg]; simp [hs15_a0]
            have hs16_a1 : s16.reg 11#5 = addr a.out := by rw [hs16_eq, cpuStep_srli1, cpuPut_reg]; simp [hs15_a1]
            have hs16_t0 : s16.reg 5#5 = BitVec.ofNat 64 (qNat / 2) := by
              rw [hs16_eq, cpuStep_srli1, cpuPut_reg]; simp [hs15_t0, shr1_eq_div2 qNat hq_lt]
            have hs16_ra : s16.reg 1#5 = e.cpu.reg 1#5 := by rw [hs16_eq, cpuStep_srli1, cpuPut_reg]; simp [hs15_ra]
            have hs16_sp : s16.reg 2#5 = e.cpu.reg 2#5 := by rw [hs16_eq, cpuStep_srli1, cpuPut_reg]; simp [hs15_sp]
            have hs16_pres : ∀ r ∈ lp64dPreservedRegs, s16.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
              intro r hr; rw [hs16_eq, cpuStep_srli1, cpuPut_reg]
              have hne : BitVec.ofNat 5 r ≠ 5#5 := by
                simp [lp64dPreservedRegs] at hr; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
              have hne0 : BitVec.ofNat 5 r ≠ 0#5 := by
                simp [lp64dPreservedRegs] at hr; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
              simp [hne, hne0, hs15_pres r hr]
            -- Step 16 (0x3e): c.ld a2, 0x80(a0)
            obtain ⟨m17, hm17, hb17, hag17⟩ := step_cld_delay_at true m16 s16 e.base 0x3e rfl
              hag16 hb16 hwin hba (hs16_mem ▸ himg_s0) himgR' hpad hrw' hs16_pc a hdel_fit hdel_al hs16_a0 hdel_perm
            obtain ⟨s17, hs17_eq⟩ : ∃ s17 : CPU, s17 = cpuStep s16 i_cld_delay := ⟨_, rfl⟩
            rw [← hs17_eq] at hag17
            have hs17_pc : s17.pc = e.base + BitVec.ofNat 64 0x40 := by
              rw [hs17_eq, cpuStep_cld_delay, cpuPut_pc, cpuAdvance_pc, hs16_pc, BitVec.add_assoc]; rfl
            have hs17_mem : s17.mem = e.cpu.mem := by rw [hs17_eq, cpuStep_cld_delay, cpuPut_mem, cpuAdvance_mem, hs16_mem]
            have hs17_a1 : s17.reg 11#5 = addr a.out := by rw [hs17_eq, cpuStep_cld_delay, cpuPut_reg]; simp [hs16_a1]
            have hs17_a2 : s17.reg 12#5 = BitVec.ofNat 64 (delayAt m a) := by
              rw [hs17_eq, cpuStep_cld_delay, cpuPut_reg]
              simp only [hs16_a0, hs16_mem, hm_eq]
              rw [show addr a.config + 128#64 = addr (a.config + CONFIG_MIN_VALIDATOR_WITHDRAWABILITY_DELAY) from by
                simpa [CONFIG_MIN_VALIDATOR_WITHDRAWABILITY_DELAY] using
                  addr_add_nat a.config 128 (by unfold Fits CONFIG_MIN_VALIDATOR_WITHDRAWABILITY_DELAY at hdel_fit; omega)]
              rw [read64Mem_eq_ofNat_u64At m _ hdel_fit]; rfl
            have hs17_t0 : s17.reg 5#5 = BitVec.ofNat 64 (qNat / 2) := by rw [hs17_eq, cpuStep_cld_delay, cpuPut_reg]; simp [hs16_t0]
            have hs17_ra : s17.reg 1#5 = e.cpu.reg 1#5 := by rw [hs17_eq, cpuStep_cld_delay, cpuPut_reg]; simp [hs16_ra]
            have hs17_sp : s17.reg 2#5 = e.cpu.reg 2#5 := by rw [hs17_eq, cpuStep_cld_delay, cpuPut_reg]; simp [hs16_sp]
            have hs17_pres : ∀ r ∈ lp64dPreservedRegs, s17.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
              intro r hr; rw [hs17_eq, cpuStep_cld_delay, cpuPut_reg]
              have hne : BitVec.ofNat 5 r ≠ 12#5 := by
                simp [lp64dPreservedRegs] at hr; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
              have hne0 : BitVec.ofNat 5 r ≠ 0#5 := by
                simp [lp64dPreservedRegs] at hr; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
              simp [hne, hne0, hs16_pres r hr]
            -- Step 17 (0x40): add a3, a2, t0
            obtain ⟨m18, hm18, hb18, hag18⟩ := step_base_gpr true m17 s17 e.base 0x40 (by simp [forkTextBytes]) (by decide)
              0x005606b3#32 lw1_40 (by decide) i_add_res (dec_add_res m17 hb17)
              13#5 (s17.reg 12#5 + s17.reg 5#5)
              (by simpa [i_add_res] using exec_RTYPE (setNextPC m17 (cpuAdvance s17 4).pc) s17 (hag17.regs.next _) 5#5 12#5 13#5 .ADD)
              hag17 hb17 hwin hba (hs17_mem ▸ himg_s0) himgR' hpad hs17_pc (cpuStep_add_res s17)
            obtain ⟨s18, hs18_eq⟩ : ∃ s18 : CPU, s18 = cpuStep s17 i_add_res := ⟨_, rfl⟩
            rw [← hs18_eq] at hag18
            have hs18_pc : s18.pc = e.base + BitVec.ofNat 64 0x44 := by
              rw [hs18_eq, cpuStep_add_res, cpuPut_pc, cpuAdvance_pc, hs17_pc, BitVec.add_assoc]; rfl
            have hs18_mem : s18.mem = e.cpu.mem := by rw [hs18_eq, cpuStep_add_res, cpuPut_mem, cpuAdvance_mem, hs17_mem]
            have hs18_a1 : s18.reg 11#5 = addr a.out := by rw [hs18_eq, cpuStep_add_res, cpuPut_reg]; simp [hs17_a1]
            have hs18_a2 : s18.reg 12#5 = BitVec.ofNat 64 (delayAt m a) := by rw [hs18_eq, cpuStep_add_res, cpuPut_reg]; simp [hs17_a2]
            have hs18_a3 : s18.reg 13#5 = BitVec.ofNat 64 (delayAt m a) + BitVec.ofNat 64 (qNat / 2) := by
              rw [hs18_eq, cpuStep_add_res, cpuPut_reg]; simp [hs17_a2, hs17_t0]
            have hs18_ra : s18.reg 1#5 = e.cpu.reg 1#5 := by rw [hs18_eq, cpuStep_add_res, cpuPut_reg]; simp [hs17_ra]
            have hs18_sp : s18.reg 2#5 = e.cpu.reg 2#5 := by rw [hs18_eq, cpuStep_add_res, cpuPut_reg]; simp [hs17_sp]
            have hs18_pres : ∀ r ∈ lp64dPreservedRegs, s18.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
              intro r hr; rw [hs18_eq, cpuStep_add_res, cpuPut_reg]
              have hne : BitVec.ofNat 5 r ≠ 13#5 := by
                simp [lp64dPreservedRegs] at hr; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
              have hne0 : BitVec.ofNat 5 r ≠ 0#5 := by
                simp [lp64dPreservedRegs] at hr; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
              simp [hne, hne0, hs17_pres r hr]
            -- Step 18 (0x44): bltu a3, a2, +10 (target 0x4e)
            obtain ⟨m19, hm19, hb19, hag19⟩ := step_bltu_a3_a2_at true m18 s18 e.base 0x44 rfl
              hag18 hb18 hwin hba (hs18_mem ▸ himg_s0) himgR' hpad hs18_pc
            obtain ⟨s19, hs19_eq⟩ : ∃ s19 : CPU, s19 = cpuStep s18 i_bltu_a3_a2 := ⟨_, rfl⟩
            rw [← hs19_eq] at hag19
            have hdel_lt : delayAt m a < 2 ^ 64 := SailData.Mem.u64At_lt m _
            have h6_iff : (s18.reg 13#5).toNat < (s18.reg 12#5).toNat ↔ 2 ^ 64 ≤ delayAt m a + qNat / 2 := by
              rw [hs18_a3, hs18_a2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdel_lt]
              exact add_wrap_lt_iff (delayAt m a) (qNat / 2) hdel_lt hq2_lt
            by_cases hc6 : delayAt m a + qNat / 2 < 2 ^ 64
            rotate_left
            · have htak : (s18.reg 13#5).toNat < (s18.reg 12#5).toNat := h6_iff.mpr (by omega)
              have hs19_pc : s19.pc = e.base + BitVec.ofNat 64 0x4e := by
                rw [hs19_eq, cpuStep_bltu_a3_a2]; rw [ite_eq_left htak, hs18_pc, BitVec.add_assoc]; rfl
              have hs19_mem : s19.mem = e.cpu.mem := by rw [hs19_eq, cpuStep_bltu_a3_a2]; rw [ite_eq_left htak]; exact hs18_mem
              have hs19_ra : s19.reg 1#5 = e.cpu.reg 1#5 := by rw [hs19_eq, cpuStep_bltu_a3_a2]; rw [ite_eq_left htak]; exact hs18_ra
              have hs19_sp : s19.reg 2#5 = e.cpu.reg 2#5 := by rw [hs19_eq, cpuStep_bltu_a3_a2]; rw [ite_eq_left htak]; exact hs18_sp
              have hs19_pres : ∀ r ∈ lp64dPreservedRegs, s19.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
                intro r hr; rw [hs19_eq, cpuStep_bltu_a3_a2]; rw [ite_eq_left htak]; exact hs18_pres r hr
              obtain ⟨m20, m21, s20, f, hm20, hs20_eq, hm21, hf_eq, hag20, hag21, hf_mem, hf_a0, hs20_sp, hret⟩ :=
                step_gloas_err_tail e hwin hba himg_s0 himgR' hpad hadm.raEven m19 s19 hag19 hb19
                  hs19_pc hs19_mem hs19_ra hs19_sp hs19_pres
              let evs : List Event :=
                [⟨e.cpu.pc, e.cpu.reg 2#5, dataAccessesAt e.cpu i_ld_eg, none⟩,
                 ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 i_ld_con, none⟩,
                 ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 i_cli3, none⟩,
                 ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 i_mulhu_3e, none⟩,
                 ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 i_bne1, none⟩,
                 ⟨s5.pc, s5.reg 2#5, dataAccessesAt s5 i_mul_3e, none⟩,
                 ⟨s6.pc, s6.reg 2#5, dataAccessesAt s6 i_mulhu_3ec, none⟩,
                 ⟨s7.pc, s7.reg 2#5, dataAccessesAt s7 i_bne2, none⟩,
                 ⟨s8.pc, s8.reg 2#5, dataAccessesAt s8 i_mul_3ec, none⟩,
                 ⟨s9.pc, s9.reg 2#5, dataAccessesAt s9 i_add_2c, none⟩,
                 ⟨s10.pc, s10.reg 2#5, dataAccessesAt s10 i_bltu_2c, none⟩,
                 ⟨s11.pc, s11.reg 2#5, dataAccessesAt s11 i_add_den, none⟩,
                 ⟨s12.pc, s12.reg 2#5, dataAccessesAt s12 i_bltu_den, none⟩,
                 ⟨s13.pc, s13.reg 2#5, dataAccessesAt s13 i_beq_den, none⟩,
                 ⟨s14.pc, s14.reg 2#5, dataAccessesAt s14 i_divu, none⟩,
                 ⟨s15.pc, s15.reg 2#5, dataAccessesAt s15 i_srli1, none⟩,
                 ⟨s16.pc, s16.reg 2#5, dataAccessesAt s16 i_cld_delay, none⟩,
                 ⟨s17.pc, s17.reg 2#5, dataAccessesAt s17 i_add_res, none⟩,
                 ⟨s18.pc, s18.reg 2#5, dataAccessesAt s18 i_bltu_a3_a2, none⟩,
                 ⟨s19.pc, s19.reg 2#5, dataAccessesAt s19 i_li4, none⟩,
                 ⟨s20.pc, s20.reg 2#5, dataAccessesAt s20 i_jr, none⟩]
              have hwalk : SailWalk e.canRead e.sail e.cpu m21 f evs :=
                .step rfl hm1 hs1_eq hag1
                  (.step rfl hm2 hs2_eq hag2
                    (.step rfl hm3 hs3_eq hag3
                      (.step rfl hm4 hs4_eq hag4
                        (.step rfl hm5 hs5_eq hag5
                          (.step rfl hm6 hs6_eq hag6
                            (.step rfl hm7 hs7_eq hag7
                              (.step rfl hm8 hs8_eq hag8
                                (.step rfl hm9 hs9_eq hag9
                                  (.step rfl hm10 hs10_eq hag10
                                    (.step rfl hm11 hs11_eq hag11
                                      (.step rfl hm12 hs12_eq hag12
                                        (.step rfl hm13 hs13_eq hag13
                                          (.step rfl hm14 hs14_eq hag14
                                            (.step rfl hm15 hs15_eq hag15
                                              (.step rfl hm16 hs16_eq hag16
                                                (.step rfl hm17 hs17_eq hag17
                                                  (.step rfl hm18 hs18_eq hag18
                                                    (.step rfl hm19 hs19_eq hag19
                                                      (.step rfl hm20 hs20_eq hag20
                                                        (.last rfl hm21 hf_eq hag21))))))))))))))))))))
              have hc6' : ¬(delayAt m a + ((3 * churnGloasAt m a * consolidationChurnAt m a) /
                  (2 * consolidationChurnAt m a + 3 * churnGloasAt m a)) / 2 < 2 ^ 64) := hc6
              have hsp_val : specVal m a = none := by
                dsimp only [specVal, gloasSpec]
                rw [ite_eq_left hgloas, ite_eq_left hc1, ite_eq_left hc2, ite_eq_left hc3, ite_eq_left hc4, ite_eq_right hc5, ite_eq_right hc6']
              have hreads_in : ∀ p ∈ Contract.dataBytes e false evs, spec.readable m a p := by
                intro p hp
                simp [Contract.dataBytes, evs, dataAccessesAt, DataAccess.addresses] at hp
                rcases hp with ⟨⟨j, hj, rfl⟩, _⟩ | ⟨⟨j, hj, rfl⟩, _⟩ | ⟨⟨j, hj, rfl⟩, _⟩
                · exact heg_in j hj
                · rw [hs1_a0, ← ha0]; exact hcon_in j hj
                · rw [hs16_a0, ← ha0]; exact hdel_in j hj
              have hwrites_in : ∀ p ∈ Contract.dataBytes e true evs, spec.writable m a p := by
                intro p hp; simp [Contract.dataBytes, evs, dataAccessesAt] at hp
              have hproj : Contract.project e f evs =
                  { status := Status.INVALID_OVERFLOW, after := f.mem, reads := Contract.dataBytes e false evs,
                    writes := Contract.dataBytes e true evs, calls := [], effects := [], stack := 0, steps := evs.length } := by
                have hst : (f.reg 10).toNat = Status.INVALID_OVERFLOW := by change (f.reg 10#5).toNat = 4; rw [hf_a0]; rfl
                have hcl : Contract.calls e evs = [] := by simp [Contract.calls, evs]
                have hsk : Contract.stackUse e evs = 0 := by
                  simp [Contract.stackUse, evs, hs1_sp, hs2_sp, hs3_sp, hs4_sp, hs5_sp, hs6_sp, hs7_sp, hs8_sp,
                    hs9_sp, hs10_sp, hs11_sp, hs12_sp, hs13_sp, hs14_sp, hs15_sp, hs16_sp, hs17_sp, hs18_sp, hs19_sp, hs20_sp]
                  have hlt := (e.cpu.reg 2#5).isLt; omega
                dsimp only [Contract.project]; rw [hst, hcl, hsk]
              exact ⟨⟨m21, f⟩, evs, hwalk, by rw [hsp_val]; exact hproj, fun v hv => by simp [hsp_val] at hv,
                fun _ p => by rw [hf_mem, hmem0], fun p _ => by rw [hf_mem, hmem0],
                hreads_in, hwrites_in, hret, by simp [evs],
                (by rw [ite_eq_right (by simp [hc1]), ite_eq_right (by simp [hc2]), ite_eq_right (by simp [hc3]), ite_eq_right (by simp [hc4]), ite_eq_right hc5, ite_eq_left (by simp [hc6'])]; rfl),
                by rw [ite_eq_left ⟨hc1, hc2, hc3, hc4, hc5⟩]
                   simp [Contract.dataBytes, evs, dataAccessesAt, ha0, hs1_a0, hs16_a0,
                     addr_add_nat a.config 1368 (by unfold Fits CONFIG_CHURN_LIMIT_QUOTIENT_GLOAS at heg_fit; omega),
                     addr_add_nat a.config 1376 (by unfold Fits CONFIG_CONSOLIDATION_CHURN_LIMIT_QUOTIENT at hcon_fit; omega),
                     addr_add_nat a.config 128 (by unfold Fits CONFIG_MIN_VALIDATOR_WITHDRAWABILITY_DELAY at hdel_fit; omega)],
                by simp [hsp_val, Contract.dataBytes, evs, dataAccessesAt]⟩
            · -- Success path (22 steps)
              have hnot6 : ¬ ((s18.reg 13#5).toNat < (s18.reg 12#5).toNat) := by rw [h6_iff]; omega
              have hs19_pc : s19.pc = e.base + BitVec.ofNat 64 0x48 := by
                rw [hs19_eq, cpuStep_bltu_a3_a2]; rw [ite_eq_right hnot6, cpuAdvance_pc, hs18_pc, BitVec.add_assoc]; rfl
              have hs19_mem : s19.mem = e.cpu.mem := by rw [hs19_eq, cpuStep_bltu_a3_a2]; rw [ite_eq_right hnot6, cpuAdvance_mem, hs18_mem]
              have hs19_a1 : s19.reg 11#5 = addr a.out := by rw [hs19_eq, cpuStep_bltu_a3_a2]; rw [ite_eq_right hnot6]; exact hs18_a1
              have hs19_a3 : s19.reg 13#5 = BitVec.ofNat 64 (delayAt m a + qNat / 2) := by
                rw [hs19_eq, cpuStep_bltu_a3_a2, ite_eq_right hnot6]
                change s18.reg 13#5 = _
                rw [hs18_a3]; apply BitVec.eq_of_toNat_eq
                rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt hdel_lt, Nat.mod_eq_of_lt hq2_lt, Nat.mod_eq_of_lt hc6]
              have hs19_ra : s19.reg 1#5 = e.cpu.reg 1#5 := by rw [hs19_eq, cpuStep_bltu_a3_a2]; rw [ite_eq_right hnot6]; exact hs18_ra
              have hs19_sp : s19.reg 2#5 = e.cpu.reg 2#5 := by rw [hs19_eq, cpuStep_bltu_a3_a2]; rw [ite_eq_right hnot6]; exact hs18_sp
              have hs19_pres : ∀ r ∈ lp64dPreservedRegs, s19.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
                intro r hr; rw [hs19_eq, cpuStep_bltu_a3_a2]; rw [ite_eq_right hnot6]; exact hs18_pres r hr
              -- Step 19 (0x48): c.sd a3, 0(a1)
              obtain ⟨m20, hm20, hb20, hag20⟩ := step_csd_at true m19 s19 e.base 0x48 rfl
                hag19 hb19 hwin hba (hs19_mem ▸ himg_s0) himgR' hpad hrw' hs19_pc a hout_fit hout_al hs19_a1 hout_perm
              obtain ⟨s20, hs20_eq⟩ : ∃ s20 : CPU, s20 = cpuStep s19 i_csd := ⟨_, rfl⟩
              rw [← hs20_eq] at hag20
              have hs20_pc : s20.pc = e.base + BitVec.ofNat 64 0x4a := by
                rw [hs20_eq, cpuStep_csd, cpuAdvance_pc, hs19_pc, BitVec.add_assoc]; rfl
              have hs20_mem : ∀ p, s20.mem p = store64Mem m (addr a.out) (BitVec.ofNat 64 (delayAt m a + qNat / 2)) p := by
                intro p; rw [hs20_eq, cpuStep_csd]; dsimp only [cpuAdvance]
                rw [hs19_a1, hs19_a3, show s19.mem = m from funext fun q => (hs19_mem ▸ hmem0 q)]
              have hs20_img : ∀ i < forkTextBytes true, s20.mem (e.base + BitVec.ofNat 64 i) = linkedByte true i := by
                intro i hi; rw [hs20_mem]
                have hnw : ¬spec.writable m a (e.base + BitVec.ofNat 64 i) := by
                  intro hw
                  apply hadm.dataApart (e.base + BitVec.ofNat 64 i) hw
                  change Contract.image e (e.base + BitVec.ofNat 64 i)
                  unfold Contract.image Within
                  have hno := hwin.noWrap
                  have hnat : (e.base + BitVec.ofNat 64 i).toNat = e.base.toNat + i := by
                    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
                      Nat.mod_eq_of_lt (by simp [forkTextBytes] at hi; omega : i < 2 ^ 64),
                      Nat.mod_eq_of_lt (by simp [forkTextBytes] at hno hi; omega : e.base.toNat + i < 2 ^ 64)]
                  rw [hnat, htb, hfg]; exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hi _⟩
                rw [store64Mem_outside m a.out _ hout_fit _ hnw, ← hmem0]; exact himg_s0 i hi
              have hs20_ra : s20.reg 1#5 = e.cpu.reg 1#5 := by rw [hs20_eq, cpuStep_csd_reg, hs19_ra]
              have hs20_sp : s20.reg 2#5 = e.cpu.reg 2#5 := by rw [hs20_eq, cpuStep_csd_reg, hs19_sp]
              have hs20_pres : ∀ r ∈ lp64dPreservedRegs, s20.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
                intro r hr; rw [hs20_eq, cpuStep_csd_reg]; exact hs19_pres r hr
              -- Step 20 (0x4a): c.li a0, 0
              obtain ⟨m21, hm21, hb21, hag21⟩ := step_li0_at true m20 s20 e.base 0x4a rfl
                hag20 hb20 hwin hba hs20_img himgR' hpad hs20_pc
              obtain ⟨s21, hs21_eq⟩ : ∃ s21 : CPU, s21 = cpuStep s20 i_li0 := ⟨_, rfl⟩
              rw [← hs21_eq] at hag21
              have hs21_pc : s21.pc = e.base + BitVec.ofNat 64 0x4c := by
                rw [hs21_eq, cpuStep_li0, cpuPut_pc, cpuAdvance_pc, hs20_pc, BitVec.add_assoc]; rfl
              have hs21_mem : s21.mem = s20.mem := by rw [hs21_eq, cpuStep_li0, cpuPut_mem, cpuAdvance_mem]
              have hs21_a0 : s21.reg 10#5 = 0#64 := by rw [hs21_eq, cpuStep_li0, cpuPut_reg]; rfl
              have hs21_ra : s21.reg 1#5 = e.cpu.reg 1#5 := by rw [hs21_eq, cpuStep_li0, cpuPut_reg]; simp [hs20_ra]
              have hs21_sp : s21.reg 2#5 = e.cpu.reg 2#5 := by rw [hs21_eq, cpuStep_li0, cpuPut_reg]; simp [hs20_sp]
              have hs21_pres : ∀ r ∈ lp64dPreservedRegs, s21.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
                intro r hr; rw [hs21_eq, cpuStep_li0, cpuPut_reg]
                have hne : BitVec.ofNat 5 r ≠ 10#5 := by
                  simp [lp64dPreservedRegs] at hr; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
                have hne0 : BitVec.ofNat 5 r ≠ 0#5 := by
                  simp [lp64dPreservedRegs] at hr; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
                simp [hne, hne0, hs20_pres r hr]
              have hs21_img : ∀ i < forkTextBytes true, s21.mem (e.base + BitVec.ofNat 64 i) = linkedByte true i := by
                intro i hi; rw [hs21_mem]; exact hs20_img i hi
              -- Step 21 (0x4c): c.jr ra
              obtain ⟨m22, hm22, _hb22, hag22⟩ := step_ret_at true m21 s21 e.base 0x4c (by simp [forkTextBytes]) (by decide)
                lh1_4c hag21 hb21 hwin hba hs21_img himgR' hpad hs21_pc (hs21_ra ▸ hadm.raEven)
              obtain ⟨f, hf_eq⟩ : ∃ f : CPU, f = cpuStep s21 i_jr := ⟨_, rfl⟩
              rw [← hf_eq] at hag22
              let evs : List Event :=
                [⟨e.cpu.pc, e.cpu.reg 2#5, dataAccessesAt e.cpu i_ld_eg, none⟩,
                 ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 i_ld_con, none⟩,
                 ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 i_cli3, none⟩,
                 ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 i_mulhu_3e, none⟩,
                 ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 i_bne1, none⟩,
                 ⟨s5.pc, s5.reg 2#5, dataAccessesAt s5 i_mul_3e, none⟩,
                 ⟨s6.pc, s6.reg 2#5, dataAccessesAt s6 i_mulhu_3ec, none⟩,
                 ⟨s7.pc, s7.reg 2#5, dataAccessesAt s7 i_bne2, none⟩,
                 ⟨s8.pc, s8.reg 2#5, dataAccessesAt s8 i_mul_3ec, none⟩,
                 ⟨s9.pc, s9.reg 2#5, dataAccessesAt s9 i_add_2c, none⟩,
                 ⟨s10.pc, s10.reg 2#5, dataAccessesAt s10 i_bltu_2c, none⟩,
                 ⟨s11.pc, s11.reg 2#5, dataAccessesAt s11 i_add_den, none⟩,
                 ⟨s12.pc, s12.reg 2#5, dataAccessesAt s12 i_bltu_den, none⟩,
                 ⟨s13.pc, s13.reg 2#5, dataAccessesAt s13 i_beq_den, none⟩,
                 ⟨s14.pc, s14.reg 2#5, dataAccessesAt s14 i_divu, none⟩,
                 ⟨s15.pc, s15.reg 2#5, dataAccessesAt s15 i_srli1, none⟩,
                 ⟨s16.pc, s16.reg 2#5, dataAccessesAt s16 i_cld_delay, none⟩,
                 ⟨s17.pc, s17.reg 2#5, dataAccessesAt s17 i_add_res, none⟩,
                 ⟨s18.pc, s18.reg 2#5, dataAccessesAt s18 i_bltu_a3_a2, none⟩,
                 ⟨s19.pc, s19.reg 2#5, dataAccessesAt s19 i_csd, none⟩,
                 ⟨s20.pc, s20.reg 2#5, dataAccessesAt s20 i_li0, none⟩,
                 ⟨s21.pc, s21.reg 2#5, dataAccessesAt s21 i_jr, none⟩]
              have hwalk : SailWalk e.canRead e.sail e.cpu m22 f evs :=
                .step rfl hm1 hs1_eq hag1
                  (.step rfl hm2 hs2_eq hag2
                    (.step rfl hm3 hs3_eq hag3
                      (.step rfl hm4 hs4_eq hag4
                        (.step rfl hm5 hs5_eq hag5
                          (.step rfl hm6 hs6_eq hag6
                            (.step rfl hm7 hs7_eq hag7
                              (.step rfl hm8 hs8_eq hag8
                                (.step rfl hm9 hs9_eq hag9
                                  (.step rfl hm10 hs10_eq hag10
                                    (.step rfl hm11 hs11_eq hag11
                                      (.step rfl hm12 hs12_eq hag12
                                        (.step rfl hm13 hs13_eq hag13
                                          (.step rfl hm14 hs14_eq hag14
                                            (.step rfl hm15 hs15_eq hag15
                                              (.step rfl hm16 hs16_eq hag16
                                                (.step rfl hm17 hs17_eq hag17
                                                  (.step rfl hm18 hs18_eq hag18
                                                    (.step rfl hm19 hs19_eq hag19
                                                      (.step rfl hm20 hs20_eq hag20
                                                        (.step rfl hm21 hs21_eq hag21
                                                          (.last rfl hm22 hf_eq hag22)))))))))))))))))))))
              have hc6' : delayAt m a + ((3 * churnGloasAt m a * consolidationChurnAt m a) /
                  (2 * consolidationChurnAt m a + 3 * churnGloasAt m a)) / 2 < 2 ^ 64 := hc6
              have hsp_val : specVal m a = some (delayAt m a + qNat / 2) := by
                dsimp only [specVal, gloasSpec]
                rw [ite_eq_left hgloas, ite_eq_left hc1, ite_eq_left hc2, ite_eq_left hc3, ite_eq_left hc4, ite_eq_right hc5, ite_eq_left hc6']
              have hf_mem : ∀ p, f.mem p = store64Mem m (addr a.out) (BitVec.ofNat 64 (delayAt m a + qNat / 2)) p := by
                intro p; rw [hf_eq, cpuStep_jr, hs21_mem, hs20_mem]
              have hreads_in : ∀ p ∈ Contract.dataBytes e false evs, spec.readable m a p := by
                intro p hp
                simp [Contract.dataBytes, evs, dataAccessesAt, DataAccess.addresses] at hp
                rcases hp with ⟨⟨j, hj, rfl⟩, _⟩ | ⟨⟨j, hj, rfl⟩, _⟩ | ⟨⟨j, hj, rfl⟩, _⟩
                · exact heg_in j hj
                · rw [hs1_a0, ← ha0]; exact hcon_in j hj
                · rw [hs16_a0, ← ha0]; exact hdel_in j hj
              have hwrites_in : ∀ p ∈ Contract.dataBytes e true evs, spec.writable m a p := by
                intro p hp
                simp [Contract.dataBytes, evs, dataAccessesAt, DataAccess.addresses] at hp
                rcases hp with ⟨⟨j, hj, rfl⟩, _⟩
                rw [hs19_a1, addr_add_nat a.out j (by unfold Fits at hout_fit; omega)]
                change Within a.out 8 (addr (a.out + j))
                dsimp only [Within, addr, Lantern.Reference.addr]
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hout_fit; omega)]; omega
              have hunch : ∀ p, ¬spec.writable m a p → f.mem p = m p := fun p hnw =>
                (hf_mem p).trans (store64Mem_outside m a.out _ hout_fit p hnw)
              have hproj : Contract.project e f evs =
                  { status := Status.OK, after := f.mem, reads := Contract.dataBytes e false evs,
                    writes := Contract.dataBytes e true evs, calls := [], effects := [], stack := 0, steps := evs.length } := by
                have hst : (f.reg 10).toNat = Status.OK := by rw [hf_eq, cpuStep_jr]; change (s21.reg 10#5).toNat = 0; rw [hs21_a0]; rfl
                have hcl : Contract.calls e evs = [] := by simp [Contract.calls, evs]
                have hsk : Contract.stackUse e evs = 0 := by
                  simp [Contract.stackUse, evs, hs1_sp, hs2_sp, hs3_sp, hs4_sp, hs5_sp, hs6_sp, hs7_sp, hs8_sp,
                    hs9_sp, hs10_sp, hs11_sp, hs12_sp, hs13_sp, hs14_sp, hs15_sp, hs16_sp, hs17_sp, hs18_sp, hs19_sp, hs20_sp, hs21_sp]
                  have hlt := (e.cpu.reg 2#5).isLt; omega
                dsimp only [Contract.project]; rw [hst, hcl, hsk]
              have hret : Contract.Returned e ⟨m22, f⟩ :=
                ⟨by rw [hf_eq, cpuStep_jr]; exact hs21_ra,
                 fun r hr => by rw [hf_eq, cpuStep_jr]; exact hs21_pres r hr⟩
              have hlen_le : evs.length ≤ 22 := by simp [evs]
              have hlen_eq : evs.length =
                  (if !(3 * churnGloasAt m a < 2 ^ 64) then 7
                   else if !((3 * churnGloasAt m a) * consolidationChurnAt m a < 2 ^ 64) then 10
                   else if !(2 * consolidationChurnAt m a < 2 ^ 64) then 13
                   else if !(2 * consolidationChurnAt m a + 3 * churnGloasAt m a < 2 ^ 64) then 15
                   else if 2 * consolidationChurnAt m a + 3 * churnGloasAt m a = 0 then 16
                   else if !(delayAt m a + (((3 * churnGloasAt m a) * consolidationChurnAt m a) /
                       (2 * consolidationChurnAt m a + 3 * churnGloasAt m a)) / 2 < 2 ^ 64) then 21
                   else 22) := by
                rw [ite_eq_right (by simp [hc1]), ite_eq_right (by simp [hc2]), ite_eq_right (by simp [hc3]),
                  ite_eq_right (by simp [hc4]), ite_eq_right hc5, ite_eq_right (by simp [hc6'])]; rfl
              have hreads_eq : Contract.dataBytes e false evs =
                  (((if (3 * churnGloasAt m a < 2 ^ 64) ∧
                        ((3 * churnGloasAt m a) * consolidationChurnAt m a < 2 ^ 64) ∧
                        (2 * consolidationChurnAt m a < 2 ^ 64) ∧
                        (2 * consolidationChurnAt m a + 3 * churnGloasAt m a < 2 ^ 64) ∧
                        (2 * consolidationChurnAt m a + 3 * churnGloasAt m a ≠ 0) then
                      [⟨false, addr (a.config + 1368), 8⟩, ⟨false, addr (a.config + 1376), 8⟩, ⟨false, addr (a.config + 128), 8⟩]
                    else [⟨false, addr (a.config + 1368), 8⟩, ⟨false, addr (a.config + 1376), 8⟩]).flatMap
                      DataAccess.addresses).filter
                    fun p => !decide (Contract.stack e p) && !decide (Contract.image e p)) := by
                rw [ite_eq_left ⟨hc1, hc2, hc3, hc4, hc5⟩]
                simp [Contract.dataBytes, evs, dataAccessesAt, ha0, hs1_a0, hs16_a0,
                  addr_add_nat a.config 1368 (by unfold Fits CONFIG_CHURN_LIMIT_QUOTIENT_GLOAS at heg_fit; omega),
                  addr_add_nat a.config 1376 (by unfold Fits CONFIG_CONSOLIDATION_CHURN_LIMIT_QUOTIENT at hcon_fit; omega),
                  addr_add_nat a.config 128 (by unfold Fits CONFIG_MIN_VALIDATOR_WITHDRAWABILITY_DELAY at hdel_fit; omega)]
              have hwrites_eq : Contract.dataBytes e true evs =
                  (match specVal m a with
                   | some _ => ((DataAccess.addresses ⟨true, addr a.out, 8⟩).filter
                       fun p => !decide (Contract.stack e p) && !decide (Contract.image e p))
                   | none => []) := by
                simp [hsp_val, Contract.dataBytes, evs, dataAccessesAt, hs19_a1]
              have hproj_g : Contract.project e f evs =
                  { status := match specVal m a with | some _ => Status.OK | none => Status.INVALID_OVERFLOW
                    after := f.mem, reads := Contract.dataBytes e false evs, writes := Contract.dataBytes e true evs
                    calls := [], effects := [], stack := 0, steps := evs.length } := by
                rw [hsp_val]; exact hproj
              have hmem_ok_g : ∀ v, specVal m a = some v → ∀ p, f.mem p =
                  store64Mem m (addr a.out) (BitVec.ofNat 64 v) p := by
                intro v hv; rw [hsp_val, Option.some.injEq] at hv; subst hv; exact hf_mem
              have hmem_err_g : specVal m a = none → ∀ p, f.mem p = m p := by
                intro h; rw [hsp_val] at h; cases h
              exact ⟨⟨m22, f⟩, evs, hwalk, hproj_g, hmem_ok_g, hmem_err_g,
                hunch, hreads_in, hwrites_in, hret, hlen_le, hlen_eq, hreads_eq, hwrites_eq⟩

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a hent ⟨⟨hfix, hadm⟩, hfmatch⟩
  by_cases hgl : a.fork = .gloas
  · obtain ⟨f, evs, hwalk, hproj, hmem_ok, hmem_err, hunch, hr, hw, hret, hlen, _, _, _⟩ :=
      eval_gloas e m a hgl hent hadm hfmatch
    have hexec : e.execRun e.sail e.cpu f.sail f.cpu evs := by
      rcases hfmatch with ⟨_, _, _, _, _, _, _, _, _, _, hex⟩; rw [hex]; exact hwalk
    refine ⟨⟨f, Contract.project e f.cpu evs, evs, hexec, rfl⟩, ?_⟩
    intro f' run' ⟨evs', hw', hproj'⟩
    have hexec' : SailWalk e.canRead e.sail e.cpu f'.sail f'.cpu evs' := by
      rcases hfmatch with ⟨_, _, _, _, _, _, _, _, _, _, hex⟩; rw [hex] at hw'; exact hw'
    obtain ⟨hm_eq, hcpu_eq, rfl⟩ := SailWalk.unique hwalk hexec'
    have hf_eq : f' = f := by cases f; cases f'; cases hm_eq; cases hcpu_eq; rfl
    subst hf_eq
    rw [hproj', hproj]
    cases hsv : specVal m a with
    | some v =>
      refine ⟨⟨?_, fun p hp => Or.inl (hw p hp), fun p hp => Or.inl (hr p hp),
        fun p hnw _ _ => hunch p hnw,
        fun hne => by simp [Status.OK] at hne, fun _ => rfl,
        (fun c hc => by cases hc), (by dsimp only [spec, ComputeMinEpochsForBlockRequests.spec]; exact Nat.le_refl _),
        (by simp only [stepBound, hgl, ↓reduceIte]; exact hlen), rfl⟩, hret⟩
      dsimp only [spec, ComputeMinEpochsForBlockRequests.spec]
      rw [result_iff_specVal, hsv]
      have hm : f'.cpu.mem = store64Mem m (addr a.out) (BitVec.ofNat 64 v) := funext (hmem_ok v hsv)
      have hv_lt : v < 2 ^ 64 := specVal_lt hsv
      refine ⟨rfl, hv_lt, ?_⟩
      rw [hm, u64At_store64Mem m a.out _ hent.2.2.2.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv_lt]
    | none =>
      refine ⟨⟨?_, fun p hp => Or.inl (hw p hp), fun p hp => Or.inl (hr p hp),
        fun p hnw _ _ => hunch p hnw,
        fun _ p _ => hmem_err hsv p, fun _ => rfl,
        (fun c hc => by cases hc), (by dsimp only [spec, ComputeMinEpochsForBlockRequests.spec]; exact Nat.le_refl _),
        (by simp only [stepBound, hgl, ↓reduceIte]; exact hlen), rfl⟩, hret⟩
      dsimp only [spec, ComputeMinEpochsForBlockRequests.spec]
      rw [result_iff_specVal, hsv]
  · obtain ⟨f, evs, hwalk, hproj, hmem_ok, hmem_err, hunch, hr, hw, hret, _, _⟩ :=
      eval_preGloas e m a hgl hent hadm hfmatch
    have hexec : e.execRun e.sail e.cpu f.sail f.cpu evs := by
      rcases hfmatch with ⟨_, _, _, _, _, _, _, _, _, _, hex⟩; rw [hex]; exact hwalk
    refine ⟨⟨f, Contract.project e f.cpu evs, evs, hexec, rfl⟩, ?_⟩
    intro f' run' ⟨evs', hw', hproj'⟩
    have hexec' : SailWalk e.canRead e.sail e.cpu f'.sail f'.cpu evs' := by
      rcases hfmatch with ⟨_, _, _, _, _, _, _, _, _, _, hex⟩; rw [hex] at hw'; exact hw'
    obtain ⟨hm_eq, hcpu_eq, rfl⟩ := SailWalk.unique hwalk hexec'
    have hf_eq : f' = f := by cases f; cases f'; cases hm_eq; cases hcpu_eq; rfl
    subst hf_eq
    rw [hproj', hproj]
    by_cases hsum : delayAt m a + churnAt m a / 2 < 2 ^ 64
    · simp only [hsum, ↓reduceIte]
      have hsv : specVal m a = some (delayAt m a + churnAt m a / 2) := by
        simp [specVal, hgl, preGloasSpec, hsum]
      refine ⟨⟨?_, fun p hp => Or.inl (hw p hp), fun p hp => Or.inl (hr p hp),
        fun p hnw _ _ => hunch p hnw,
        fun hne => by simp [Status.OK] at hne, fun _ => rfl,
        (fun c hc => by cases hc), (by dsimp only [spec, ComputeMinEpochsForBlockRequests.spec]; exact Nat.le_refl _),
        (by simp [stepBound, hgl]), rfl⟩, hret⟩
      dsimp only [spec, ComputeMinEpochsForBlockRequests.spec]
      rw [result_iff_specVal, hsv]
      have hm : f'.cpu.mem = store64Mem m (addr a.out) (BitVec.ofNat 64 (delayAt m a + churnAt m a / 2)) :=
        funext (hmem_ok hsum)
      refine ⟨rfl, hsum, ?_⟩
      rw [hm, u64At_store64Mem m a.out _ hent.2.2.2.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsum]
    · simp only [hsum, ↓reduceIte]
      have hge : 2 ^ 64 ≤ delayAt m a + churnAt m a / 2 := by omega
      have hsv : specVal m a = none := by simp [specVal, hgl, preGloasSpec, hsum]
      refine ⟨⟨?_, fun p hp => Or.inl (hw p hp), fun p hp => Or.inl (hr p hp),
        fun p hnw _ _ => hunch p hnw,
        fun _ p _ => hmem_err hge p, fun _ => rfl,
        (fun c hc => by cases hc), (by dsimp only [spec, ComputeMinEpochsForBlockRequests.spec]; exact Nat.le_refl _),
        (by simp [stepBound, hgl]), rfl⟩, hret⟩
      dsimp only [spec, ComputeMinEpochsForBlockRequests.spec]
      rw [result_iff_specVal, hsv]

private theorem u64At_eq_of_pub {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (hcfg : Fits a.config CONFIG_SIZE) (off : Nat) (hoff : off + 8 ≤ CONFIG_SIZE)
    (hpub : ∀ p, spec.readable m₁ a p → m₁ p = m₂ p) :
    u64At m₁ (a.config + off) = u64At m₂ (a.config + off) := by
  have hfit : Fits (a.config + off) 8 := by unfold Fits at hcfg ⊢; omega
  have hbyte : ∀ j < 8, m₁ (addr (a.config + off + j)) = m₂ (addr (a.config + off + j)) := by
    intro j hj
    apply hpub
    change Within a.config CONFIG_SIZE (addr (a.config + off + j))
    dsimp only [Within, Lantern.Reference.addr]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit; omega)]
    omega
  simp only [u64At, readLE, byteAt]
  have h0 := hbyte 0 (by omega); have h1 := hbyte 1 (by omega)
  have h2 := hbyte 2 (by omega); have h3 := hbyte 3 (by omega)
  have h4 := hbyte 4 (by omega); have h5 := hbyte 5 (by omega)
  have h6 := hbyte 6 (by omega); have h7 := hbyte 7 (by omega)
  simp only [Nat.add_zero] at h0
  rw [h0, show a.config + off + 1 = a.config + off + 1 from rfl, h1]
  rw [show a.config + off + 1 + 1 = a.config + off + 2 from rfl, h2]
  rw [show a.config + off + 2 + 1 = a.config + off + 3 from rfl, h3]
  rw [show a.config + off + 3 + 1 = a.config + off + 4 from rfl, h4]
  rw [show a.config + off + 4 + 1 = a.config + off + 5 from rfl, h5]
  rw [show a.config + off + 5 + 1 = a.config + off + 6 from rfl, h6]
  rw [show a.config + off + 6 + 1 = a.config + off + 7 from rfl, h7]

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent₁ hent₂
    ⟨⟨hfix₁, hadm₁⟩, hfmatch₁⟩ ⟨⟨hfix₂, hadm₂⟩, hfmatch₂⟩
    hsame hpub ⟨evs₁, hw₁, hr₁⟩ ⟨evs₂, hw₂, hr₂⟩
  change Contract.Env at e₁ e₂
  obtain ⟨hbase_eq, htb_eq, _, hsb_eq, _, _, hsp_eq, _⟩ := hsame
  have hfilt_eq : (fun p => !decide (Contract.stack e₁ p) && !decide (Contract.image e₁ p)) =
      (fun p => !decide (Contract.stack e₂ p) && !decide (Contract.image e₂ p)) := by
    funext p
    have hsp' : e₁.cpu.reg 2#5 = e₂.cpu.reg 2#5 := hsp_eq
    have hstk : decide (Contract.stack e₁ p) = decide (Contract.stack e₂ p) :=
      decide_eq_decide.mpr (by simp [Contract.stack, hsp', hsb_eq])
    have himg : decide (Contract.image e₁ p) = decide (Contract.image e₂ p) :=
      decide_eq_decide.mpr (by simp [Contract.image, hbase_eq, htb_eq])
    rw [hstk, himg]
  have hw₁' : SailWalk e₁.canRead e₁.sail e₁.cpu f₁.sail f₁.cpu evs₁ := by
    rcases hfmatch₁ with ⟨_, _, _, _, _, _, _, _, _, _, hex⟩; rw [hex] at hw₁; exact hw₁
  have hw₂' : SailWalk e₂.canRead e₂.sail e₂.cpu f₂.sail f₂.cpu evs₂ := by
    rcases hfmatch₂ with ⟨_, _, _, _, _, _, _, _, _, _, hex⟩; rw [hex] at hw₂; exact hw₂
  have hdel_eq : delayAt m₁ a = delayAt m₂ a :=
    u64At_eq_of_pub hent₁.2.1 CONFIG_MIN_VALIDATOR_WITHDRAWABILITY_DELAY (by unfold CONFIG_MIN_VALIDATOR_WITHDRAWABILITY_DELAY CONFIG_SIZE; omega) (fun p hp => hpub p hp id)
  have hch_eq : churnAt m₁ a = churnAt m₂ a :=
    u64At_eq_of_pub hent₁.2.1 CONFIG_CHURN_LIMIT_QUOTIENT (by unfold CONFIG_CHURN_LIMIT_QUOTIENT CONFIG_SIZE; omega) (fun p hp => hpub p hp id)
  have heg_eq : churnGloasAt m₁ a = churnGloasAt m₂ a :=
    u64At_eq_of_pub hent₁.2.1 CONFIG_CHURN_LIMIT_QUOTIENT_GLOAS (by unfold CONFIG_CHURN_LIMIT_QUOTIENT_GLOAS CONFIG_SIZE; omega) (fun p hp => hpub p hp id)
  have hcon_eq : consolidationChurnAt m₁ a = consolidationChurnAt m₂ a :=
    u64At_eq_of_pub hent₁.2.1 CONFIG_CONSOLIDATION_CHURN_LIMIT_QUOTIENT (by unfold CONFIG_CONSOLIDATION_CHURN_LIMIT_QUOTIENT CONFIG_SIZE; omega) (fun p hp => hpub p hp id)
  by_cases hgl : a.fork = .gloas
  · have hsp_eq : specVal m₁ a = specVal m₂ a := by
      simp [specVal, hgl, gloasSpec, hdel_eq, heg_eq, hcon_eq]
    obtain ⟨f₁', evs₁', hdw₁', hproj₁, _, _, _, _, _, _, _, hst₁, hr₁_eq, hw₁_eq⟩ :=
      eval_gloas e₁ m₁ a hgl hent₁ hadm₁ hfmatch₁
    obtain ⟨f₂', evs₂', hdw₂', hproj₂, _, _, _, _, _, _, _, hst₂, hr₂_eq, hw₂_eq⟩ :=
      eval_gloas e₂ m₂ a hgl hent₂ hadm₂ hfmatch₂
    obtain ⟨_, hcpu₁, rfl⟩ := SailWalk.unique hw₁' hdw₁'
    obtain ⟨_, hcpu₂, rfl⟩ := SailWalk.unique hw₂' hdw₂'
    rw [hr₁, hr₂, hcpu₁, hcpu₂, hproj₁, hproj₂, hst₁, hst₂]
    simp only [hsp_eq, hr₁_eq, hr₂_eq, hw₁_eq, hw₂_eq,
      hdel_eq, heg_eq, hcon_eq, hfilt_eq, and_self]
  · obtain ⟨f₁', evs₁', hdw₁', hproj₁, _, _, _, _, _, _, hr₁_eq, hw₁_eq⟩ :=
      eval_preGloas e₁ m₁ a hgl hent₁ hadm₁ hfmatch₁
    obtain ⟨f₂', evs₂', hdw₂', hproj₂, _, _, _, _, _, _, hr₂_eq, hw₂_eq⟩ :=
      eval_preGloas e₂ m₂ a hgl hent₂ hadm₂ hfmatch₂
    obtain ⟨_, hcpu₁, rfl⟩ := SailWalk.unique hw₁' hdw₁'
    obtain ⟨_, hcpu₂, rfl⟩ := SailWalk.unique hw₂' hdw₂'
    rw [hr₁, hr₂, hcpu₁, hcpu₂, hproj₁, hproj₂]
    simp only [hr₁_eq, hr₂_eq, hw₁_eq, hw₂_eq, hdel_eq, hch_eq, hfilt_eq, and_self]

private theorem pairwise_range_map (base n : Nat) :
    ((List.range n).map (base + ·)).Pairwise (fun x y => (x == y) = false) := by
  have hr : ∀ k, ((List.range k).map (base + ·)).Pairwise (fun x y => x < y) := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.pairwise_append]
      refine ⟨ih, by simp, fun x hx y hy => ?_⟩
      simp only [List.mem_map, List.mem_range] at hx hy
      rcases hx with ⟨i, hi, rfl⟩
      simp only [List.mem_singleton] at hy
      rcases hy with ⟨a, rfl, rfl⟩; omega
  exact (hr n).imp (fun {x y} h => by simp; omega)

private def nvArgs : Args := ⟨.deneb, 0x80020000, 0x80030000⟩
private def nvBase : Addr := 0x80001000#64
private def nvRa : Addr := 0x80010000#64
private def nvSp : Addr := 0x80040000#64

private def nvCanRead : Addr → Nat → Bool := fun p n =>
  if n == 1 then
    decide ((0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 24) ∨
      (0x80020000 ≤ p.toNat ∧ p.toNat < 0x80020000 + CONFIG_SIZE) ∨
      (0x80030000 ≤ p.toNat ∧ p.toNat < 0x80030000 + 8))
  else false

private def nvCanWrite : Addr → Nat → Bool := fun p n =>
  if n == 1 then decide (0x80030000 ≤ p.toNat ∧ p.toNat < 0x80030000 + 8)
  else false

private def nvMem : Lantern.Reference.Memory := fun p =>
  if 0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 22 then linkedByte false (p.toNat - 0x80001000)
  else 0#8

private def nvCpu : CPU :=
  { pc := nvBase
    regs := fun r =>
      if r = 1#5 then nvRa
      else if r = 2#5 then nvSp
      else if r = 10#5 then addr nvArgs.config
      else if r = 11#5 then addr nvArgs.out
      else 0#64
    mem := nvMem }

private def nvAddrs : List Nat :=
  (List.range 24).map (0x80001000 + ·) ++
  (List.range CONFIG_SIZE).map (0x80020000 + ·) ++
  (List.range 8).map (0x80030000 + ·)

private def nvMemMap : Std.ExtHashMap Nat (BitVec 8) :=
  Std.ExtHashMap.ofList (nvAddrs.map fun q => (q, nvMem (BitVec.ofNat 64 q)))

private def nvSail : SailMachine :=
  scalarStateInit nvCpu.pc nvCpu.reg nvMemMap

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  have hboard : ScalarBoard nvSail := scalarStateInit_board nvCpu.pc nvCpu.reg nvMemMap
  have hregs : RegistersAgree nvSail nvCpu := scalarStateInit_regsAgree nvCpu nvMemMap
  have hnodup : nvAddrs.Pairwise (fun x y => (x == y) = false) := by
    dsimp only [nvAddrs]
    rw [List.pairwise_append]
    refine ⟨?_, pairwise_range_map 0x80030000 8, fun x hx y hy => ?_⟩
    · rw [List.pairwise_append]
      refine ⟨pairwise_range_map 0x80001000 24, pairwise_range_map 0x80020000 CONFIG_SIZE, fun x hx y hy => ?_⟩
      simp only [List.mem_map, List.mem_range] at hx hy
      rcases hx with ⟨i, hi, rfl⟩; rcases hy with ⟨j, hj, rfl⟩
      simp; omega
    · simp only [List.mem_append, List.mem_map, List.mem_range] at hx hy
      rcases hy with ⟨j, hj, rfl⟩
      rcases hx with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
      · simp; omega
      · simp; unfold CONFIG_SIZE at hi; omega
  have hram : RAMAgrees nvCanRead nvCpu.mem nvSail := by
    intro p hp
    have hp' : (0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 24) ∨
        (0x80020000 ≤ p.toNat ∧ p.toNat < 0x80020000 + CONFIG_SIZE) ∨
        (0x80030000 ≤ p.toNat ∧ p.toNat < 0x80030000 + 8) := by
      simpa [nvCanRead] using hp
    have hmem_in : p.toNat ∈ nvAddrs := by
      dsimp only [nvAddrs]
      simp only [List.mem_append, List.mem_map, List.mem_range]
      rcases hp' with h | h | h
      · left; left; exact ⟨p.toNat - 0x80001000, by omega, by omega⟩
      · left; right; exact ⟨p.toNat - 0x80020000, by omega, by omega⟩
      · right; exact ⟨p.toNat - 0x80030000, by omega, by omega⟩
    have hkv : (p.toNat, nvMem p) ∈ nvAddrs.map fun q => (q, nvMem (BitVec.ofNat 64 q)) :=
      List.mem_map.mpr ⟨p.toNat, hmem_in, by simp⟩
    have hpair : (nvAddrs.map fun q => (q, nvMem (BitVec.ofNat 64 q))).Pairwise
        (fun x y => (x.1 == y.1) = false) := by
      rw [List.pairwise_map]; exact hnodup
    have hmap : nvSail.mem.get? p.toNat =
        (Std.ExtHashMap.ofList (nvAddrs.map fun q => (q, nvMem (BitVec.ofNat 64 q))))[p.toNat]? := rfl
    rw [hmap]
    exact Std.ExtHashMap.getElem?_ofList_of_mem (beq_self_eq_true p.toNat) hpair hkv
  let e : Contract.Env :=
    { sail := nvSail
      cpu := nvCpu
      base := nvBase
      textBytes := forkTextBytes false
      entryOffset := 0
      bound := 0
      calleeName := fun _ => ""
      view := StateAgrees nvCanRead nvSail nvCpu
      board := ScalarBoard nvSail
      placed := RAMWindow nvBase (forkTextBytes false + 2) ∧ nvBase.toNat % 4 = 0 ∧
        (∀ i < forkTextBytes false, nvCpu.mem (nvBase + BitVec.ofNat 64 i) = linkedByte false i) ∧
        (nvCanRead (nvBase + BitVec.ofNat 64 (forkTextBytes false)) 1 = true ∧
         nvCanRead (nvBase + BitVec.ofNat 64 (forkTextBytes false + 1)) 1 = true)
      imageRead := ∀ p, Within nvBase.toNat (forkTextBytes false) p → nvCanRead p 1 = true
      canRead := nvCanRead
      canWrite := nvCanWrite
      execRun := SailWalk nvCanRead }
  have hplaced : RAMWindow nvBase (forkTextBytes false + 2) ∧ nvBase.toNat % 4 = 0 ∧
      (∀ i < forkTextBytes false, nvCpu.mem (nvBase + BitVec.ofNat 64 i) = linkedByte false i) ∧
      (nvCanRead (nvBase + BitVec.ofNat 64 (forkTextBytes false)) 1 = true ∧
       nvCanRead (nvBase + BitVec.ofNat 64 (forkTextBytes false + 1)) 1 = true) := by
    refine ⟨by simp [forkTextBytes]; decide, by decide, fun i hi => ?_, by decide, by decide⟩
    have hi22 : i < 22 := by simpa [forkTextBytes] using hi
    have hnat : (nvBase + BitVec.ofNat 64 i).toNat = 0x80001000 + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, show nvBase.toNat = 0x80001000 from rfl,
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 0x80001000 + i < 2 ^ 64)]
    have hc : 0x80001000 ≤ 0x80001000 + i ∧ 0x80001000 + i < 0x80001000 + 22 := by omega
    simp [nvCpu, nvMem, hnat, hc]
  have hv : ⟨none, .mainnet, some .deneb, 0⟩ ∈ variants := by simp [variants]
  have him : HasImage e ⟨none, .mainnet, some .deneb, 0⟩ :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun a ha => by
      have ha' : (0x80001000 ≤ a.toNat ∧ a.toNat < 0x80001000 + 24) ∨
          (0x80020000 ≤ a.toNat ∧ a.toNat < 0x80020000 + CONFIG_SIZE) ∨
          (0x80030000 ≤ a.toNat ∧ a.toNat < 0x80030000 + 8) := by
        simpa [e, nvCanRead] using ha
      rcases ha' with h | h | h
      · exact ⟨by omega, by omega⟩
      · unfold CONFIG_SIZE at h; exact ⟨by omega, by omega⟩
      · exact ⟨by omega, by omega⟩, rfl⟩
  refine ⟨e, nvMem, nvArgs, ⟨by decide, by unfold Fits CONFIG_SIZE nvArgs; decide,
    by decide, by unfold Fits nvArgs; decide, by unfold Apart CONFIG_SIZE nvArgs; decide⟩,
    ⟨⟨⟨_, hv, him⟩, ?_⟩, ⟨_, hv, rfl, him⟩⟩⟩
  refine
    { board := hboard
      view := ⟨hregs, hram⟩
      placed := hplaced
      imageRead := fun p hp => by
        simp only [Within, nvBase, forkTextBytes, Bool.false_eq_true, ↓reduceIte] at hp
        have : 0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 24 := by
          rw [show (0x80001000#64).toNat = 0x80001000 from rfl] at hp; omega
        simp [nvCanRead, this]
      memory := fun _ => rfl
      pc := rfl
      argCount := by decide
      argRegs := fun i hi => by
        match i with
        | 0 => rfl
        | 1 => rfl
        | n + 2 => simp [argsList] at hi; omega
      argFit := fun x hx => by simp [argsList, nvArgs] at hx; rcases hx with rfl | rfl <;> decide
      spAligned := by decide
      stackBound := rfl
      stackRAM := by decide
      raEven := by decide
      stackApart := fun p hp => by simp [Contract.stack, e, nvCpu] at hp; omega
      dataApart := fun p hp hc => by
        change 0x80030000 ≤ p.toNat ∧ p.toNat < 0x80030000 + 8 at hp
        change 0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 22 at hc
        omega
      stackPerm := fun p hp => by simp [Contract.stack, e, nvCpu] at hp; omega
      readPerm := fun p hp => by
        change 0x80020000 ≤ p.toNat ∧ p.toNat < 0x80020000 + CONFIG_SIZE at hp
        dsimp only [e, nvCanRead]
        simp [hp.1, hp.2]
      writePerm := fun p hp => by
        change 0x80030000 ≤ p.toNat ∧ p.toNat < 0x80030000 + 8 at hp
        dsimp only [e, nvCanRead, nvCanWrite]
        simp [hp.1, hp.2] }

end Lantern.RISCV64.lantern_compute_min_epochs_for_block_requests

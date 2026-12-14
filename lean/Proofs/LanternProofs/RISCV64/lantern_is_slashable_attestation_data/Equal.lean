import LanternReference.IsSlashableAttestationData
import LanternModels.RISCV64
import LanternModels.RISCV64.lantern_is_slashable_attestation_dataImage
import LanternProofs.RISCV64.Contract
import LanternProofs.RISCV64.Helpers
import LanternProofs.RISCV64.SailDataHelpers

/-!
Formal verification of `lantern_is_slashable_attestation_data` on RISC-V (`RV64GC`, LP64D),
covering all 7 guarantee groups of `ARCHITECTURE.md` section 8 across all 8 forks and both presets
(`mainnet`, `minimal`), over the pinned Sail model (`Lantern.Models.RISCV64.stepScalar`).
-/
noncomputable section

namespace Lantern.RISCV64.lantern_is_slashable_attestation_data

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models
open Lantern.Models.RISCV64
open Lantern.Models.RISCV64.lantern_is_slashable_attestation_data
open Lantern.Reference
open Lantern.Reference.IsSlashableAttestationData
open Lantern.Contract
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 4000000
set_option maxRecDepth 262144

abbrev spec := Lantern.Reference.IsSlashableAttestationData.spec
abbrev argsList := Lantern.Reference.IsSlashableAttestationData.argsList

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 125

def fetchTextBytes : Nat := 76

private theorem bytes0_size : bytes0.size = 74 := by decide

/-! ## Linked Built-Code Image (`bytes0` + `relocations0`) -/

/-- Resolve the 6 local relocations in `bytes0`:
    - `0x16`: `.local+0x22` (`R_RISCV_BRANCH`) `bne a5, a6, +12`: `0x01079063` → `0x01079663`
    - `0x1c`: `.local+0x8`  (`R_RISCV_BRANCH`) `bltu a4, t2, -20`: `0x00776063` → `0xfe7766e3`
    - `0x20`: `.local+0x30` (`R_RISCV_RVC_BRANCH`) `c.j +16`: `0xa001` → `0xa801`
    - `0x28`: `.local+0x30` (`R_RISCV_BRANCH`) `bne a5, a6, +8`: `0x01079063` → `0x01079463`
    - `0x2e`: `.local+0x44` (`R_RISCV_RVC_BRANCH`) `c.j +22`: `0xa001` → `0xa819`
    - `0x36`: `.local+0x44` (`R_RISCV_BRANCH`) `bgeu a5, a6, +14`: `0x0107f063` → `0x0107f763`. -/
def linkedByte (i : Nat) : BitVec 8 :=
  let raw : UInt8 := bytes0[i]?.getD 0
  let p : UInt8 :=
    if i = 0x17 then 0x96
    else if i = 0x1c then 0xe3
    else if i = 0x1d then 0x66
    else if i = 0x1e then 0x77
    else if i = 0x1f then 0xfe
    else if i = 0x20 then 0x01
    else if i = 0x21 then 0xa8
    else if i = 0x29 then 0x94
    else if i = 0x2e then 0x19
    else if i = 0x2f then 0xa8
    else if i = 0x37 then 0xf7
    else raw
  BitVec.ofNat 8 p.toNat

private theorem relocs_check :
    relocations0 = [
      ⟨0x16, ".local+0x22", "R_RISCV_BRANCH"⟩,
      ⟨0x1c, ".local+0x8", "R_RISCV_BRANCH"⟩,
      ⟨0x20, ".local+0x30", "R_RISCV_RVC_BRANCH"⟩,
      ⟨0x28, ".local+0x30", "R_RISCV_BRANCH"⟩,
      ⟨0x2e, ".local+0x44", "R_RISCV_RVC_BRANCH"⟩,
      ⟨0x36, ".local+0x44", "R_RISCV_BRANCH"⟩
    ] ∧ bytes0.size = 74 :=
  ⟨rfl, bytes0_size⟩

private def lHalf (off : Nat) : BitVec 16 :=
  (linkedByte (off + 1)).append (linkedByte off)

private def lWord (off : Nat) : BitVec 32 :=
  (((linkedByte (off + 3)).append (linkedByte (off + 2))).append
    (linkedByte (off + 1))).append (linkedByte off)

private theorem lh_00 : lHalf 0x00 = 0x4681#16 := by decide
private theorem lh_02 : lHalf 0x02 = 0x4701#16 := by decide
private theorem lw_04 : lWord 0x04 = 0x08000393#32 := by decide
private theorem lw_08 : lWord 0x08 = 0x00e507b3#32 := by decide
private theorem lh_0c : lHalf 0x0c = 0x639c#16 := by decide
private theorem lw_0e : lWord 0x0e = 0x00e58833#32 := by decide
private theorem lw_12 : lWord 0x12 = 0x00083803#32 := by decide
private theorem lw_16 : lWord 0x16 = 0x01079663#32 := by decide
private theorem lh_1a : lHalf 0x1a = 0x0721#16 := by decide
private theorem lw_1c : lWord 0x1c = 0xfe7766e3#32 := by decide
private theorem lh_20 : lHalf 0x20 = 0xa801#16 := by decide
private theorem lh_22 : lHalf 0x22 = 0x6d3c#16 := by decide
private theorem lw_24 : lWord 0x24 = 0x0585b803#32 := by decide
private theorem lw_28 : lWord 0x28 = 0x01079463#32 := by decide
private theorem lh_2c : lHalf 0x2c = 0x4685#16 := by decide
private theorem lh_2e : lHalf 0x2e = 0xa819#16 := by decide
private theorem lh_30 : lHalf 0x30 = 0x791c#16 := by decide
private theorem lw_32 : lWord 0x32 = 0x0305b803#32 := by decide
private theorem lw_36 : lWord 0x36 = 0x0107f763#32 := by decide
private theorem lh_3a : lHalf 0x3a = 0x6dbc#16 := by decide
private theorem lw_3c : lWord 0x3c = 0x05853803#32 := by decide
private theorem lw_40 : lWord 0x40 = 0x0107b6b3#32 := by decide
private theorem lh_44 : lHalf 0x44 = 0xe214#16 := by decide
private theorem lh_46 : lHalf 0x46 = 0x4501#16 := by decide
private theorem lh_48 : lHalf 0x48 = 0x8082#16 := by decide

private theorem rvc_00 : isRVC 0x4681#16 = true := by decide
private theorem rvc_02 : isRVC 0x4701#16 = true := by decide
private theorem rvc_0c : isRVC 0x639c#16 = true := by decide
private theorem rvc_1a : isRVC 0x0721#16 = true := by decide
private theorem rvc_20 : isRVC 0xa801#16 = true := by decide
private theorem rvc_22 : isRVC 0x6d3c#16 = true := by decide
private theorem rvc_2c : isRVC 0x4685#16 = true := by decide
private theorem rvc_2e : isRVC 0xa819#16 = true := by decide
private theorem rvc_30 : isRVC 0x791c#16 = true := by decide
private theorem rvc_3a : isRVC 0x6dbc#16 = true := by decide
private theorem rvc_44 : isRVC 0xe214#16 = true := by decide
private theorem rvc_46 : isRVC 0x4501#16 = true := by decide
private theorem rvc_48 : isRVC 0x8082#16 = true := by decide

private theorem not_rvc_04 : isRVC (lHalf 0x04) = false := by decide
private theorem not_rvc_08 : isRVC (lHalf 0x08) = false := by decide
private theorem not_rvc_0e : isRVC (lHalf 0x0e) = false := by decide
private theorem not_rvc_12 : isRVC (lHalf 0x12) = false := by decide
private theorem not_rvc_16 : isRVC (lHalf 0x16) = false := by decide
private theorem not_rvc_1c : isRVC (lHalf 0x1c) = false := by decide
private theorem not_rvc_24 : isRVC (lHalf 0x24) = false := by decide
private theorem not_rvc_28 : isRVC (lHalf 0x28) = false := by decide
private theorem not_rvc_32 : isRVC (lHalf 0x32) = false := by decide
private theorem not_rvc_36 : isRVC (lHalf 0x36) = false := by decide
private theorem not_rvc_3c : isRVC (lHalf 0x3c) = false := by decide
private theorem not_rvc_40 : isRVC (lHalf 0x40) = false := by decide

/-! ## Decoded Instructions -/

private abbrev i00 : instruction := .Make_instruction_C (.C_LI (0#6, .Regidx 13#5))
private abbrev i02 : instruction := .Make_instruction_C (.C_LI (0#6, .Regidx 14#5))
private abbrev i04 : instruction := .Make_instruction_I (.ITYPE (0x80#12, .Regidx 0#5, .Regidx 7#5, .ADDI))
private abbrev i08 : instruction := .Make_instruction_R (.RTYPE (.Regidx 14#5, .Regidx 10#5, .Regidx 15#5, .ADD))
private abbrev i0c : instruction := .Make_instruction_C (.C_LD (0#5, .Cregidx 7#3, .Cregidx 7#3))
private abbrev i0e : instruction := .Make_instruction_R (.RTYPE (.Regidx 14#5, .Regidx 11#5, .Regidx 16#5, .ADD))
private abbrev i12 : instruction := .Make_instruction_L (.LOAD (0#12, .Regidx 16#5, .Regidx 16#5, false, 8))
private abbrev i16 : instruction := .Make_instruction_B (.BTYPE (12#13, .Regidx 16#5, .Regidx 15#5, .BNE))
private abbrev i1a : instruction := .Make_instruction_C (.C_ADDI (8#6, .Regidx 14#5))
private abbrev i1c : instruction := .Make_instruction_B (.BTYPE (0x1fec#13, .Regidx 7#5, .Regidx 14#5, .BLTU))
private abbrev i20 : instruction := .Make_instruction_C (.C_J 8#11)
private abbrev i22 : instruction := .Make_instruction_C (.C_LD (11#5, .Cregidx 2#3, .Cregidx 7#3))
private abbrev i24 : instruction := .Make_instruction_L (.LOAD (88#12, .Regidx 11#5, .Regidx 16#5, false, 8))
private abbrev i28 : instruction := .Make_instruction_B (.BTYPE (8#13, .Regidx 16#5, .Regidx 15#5, .BNE))
private abbrev i2c : instruction := .Make_instruction_C (.C_LI (1#6, .Regidx 13#5))
private abbrev i2e : instruction := .Make_instruction_C (.C_J 11#11)
private abbrev i30 : instruction := .Make_instruction_C (.C_LD (6#5, .Cregidx 2#3, .Cregidx 7#3))
private abbrev i32 : instruction := .Make_instruction_L (.LOAD (48#12, .Regidx 11#5, .Regidx 16#5, false, 8))
private abbrev i36 : instruction := .Make_instruction_B (.BTYPE (14#13, .Regidx 16#5, .Regidx 15#5, .BGEU))
private abbrev i3a : instruction := .Make_instruction_C (.C_LD (11#5, .Cregidx 3#3, .Cregidx 7#3))
private abbrev i3c : instruction := .Make_instruction_L (.LOAD (88#12, .Regidx 10#5, .Regidx 16#5, false, 8))
private abbrev i40 : instruction := .Make_instruction_R (.RTYPE (.Regidx 16#5, .Regidx 15#5, .Regidx 13#5, .SLTU))
private abbrev i44 : instruction := .Make_instruction_C (.C_SD (0#5, .Cregidx 4#3, .Cregidx 5#3))
private abbrev i46 : instruction := .Make_instruction_C (.C_LI (0#6, .Regidx 10#5))
private abbrev i48 : instruction := .Make_instruction_C (.C_JR (.Regidx 1#5))

private theorem dec_00 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x4681#16).run m = .ok i00 m := by
  unfold ext_decode_compressed encdec_compressed_backwards i00
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    run_zca_ok m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]

private theorem dec_02 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x4701#16).run m = .ok i02 m := by
  unfold ext_decode_compressed encdec_compressed_backwards i02
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    run_zca_ok m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_04 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x08000393#32).run m = .ok i04 m := by
  unfold ext_decode encdec_backwards i04
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_08 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00e507b3#32).run m = .ok i08 m := by
  unfold ext_decode encdec_backwards i08
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_0c (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x639c#16).run m = .ok i0c m := by
  unfold ext_decode_compressed encdec_compressed_backwards i0c
  simp (config := {decide := true}) [encdec_creg_backwards, run_andM, Functions.xlen,
    run_zca_ok m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_0e (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00e58833#32).run m = .ok i0e m := by
  unfold ext_decode encdec_backwards i0e
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_12 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00083803#32).run m = .ok i12 m := by
  unfold ext_decode encdec_backwards i12
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_16 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x01079663#32).run m = .ok i16 m := by
  unfold ext_decode encdec_backwards i16
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_1a (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x0721#16).run m = .ok i1a m := by
  unfold ext_decode_compressed encdec_compressed_backwards i1a
  simp (config := {decide := true}) [bne_regidx, zreg, zero_extend, Sail.BitVec.zeroExtend,
    run_andM, run_encdec_reg_ok, Functions.xlen, run_zca_ok m b.bare,
    Sail.BitVec.extractLsb, BitVec.extractLsb]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_1c (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0xfe7766e3#32).run m = .ok i1c m := by
  unfold ext_decode encdec_backwards i1c
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_20 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xa801#16).run m = .ok i20 m := by
  unfold ext_decode_compressed encdec_compressed_backwards i20
  simp (config := {decide := true}) [run_andM, Functions.xlen, run_zca_ok m b.bare,
    Sail.BitVec.extractLsb, BitVec.extractLsb]

private theorem dec_22 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x6d3c#16).run m = .ok i22 m := by
  unfold ext_decode_compressed encdec_compressed_backwards i22
  simp (config := {decide := true}) [encdec_creg_backwards, run_andM, Functions.xlen,
    run_zca_ok m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_24 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0585b803#32).run m = .ok i24 m := by
  unfold ext_decode encdec_backwards i24
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_28 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x01079463#32).run m = .ok i28 m := by
  unfold ext_decode encdec_backwards i28
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_2c (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x4685#16).run m = .ok i2c m := by
  unfold ext_decode_compressed encdec_compressed_backwards i2c
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    run_zca_ok m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]

private theorem dec_2e (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xa819#16).run m = .ok i2e m := by
  unfold ext_decode_compressed encdec_compressed_backwards i2e
  simp (config := {decide := true}) [run_andM, Functions.xlen, run_zca_ok m b.bare,
    Sail.BitVec.extractLsb, BitVec.extractLsb]

private theorem dec_30 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x791c#16).run m = .ok i30 m := by
  unfold ext_decode_compressed encdec_compressed_backwards i30
  simp (config := {decide := true}) [encdec_creg_backwards, run_andM, Functions.xlen,
    run_zca_ok m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_32 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0305b803#32).run m = .ok i32 m := by
  unfold ext_decode encdec_backwards i32
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_36 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0107f763#32).run m = .ok i36 m := by
  unfold ext_decode encdec_backwards i36
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_3a (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x6dbc#16).run m = .ok i3a m := by
  unfold ext_decode_compressed encdec_compressed_backwards i3a
  simp (config := {decide := true}) [encdec_creg_backwards, run_andM, Functions.xlen,
    run_zca_ok m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_3c (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x05853803#32).run m = .ok i3c m := by
  unfold ext_decode encdec_backwards i3c
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_40 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0107b6b3#32).run m = .ok i40 m := by
  unfold ext_decode encdec_backwards i40
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_44 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xe214#16).run m = .ok i44 m := by
  unfold ext_decode_compressed encdec_compressed_backwards i44
  simp (config := {decide := true}) [encdec_creg_backwards, run_andM, Functions.xlen,
    run_zca_ok m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]

private theorem dec_46 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x4501#16).run m = .ok i46 m := by
  unfold ext_decode_compressed encdec_compressed_backwards i46
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    run_zca_ok m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]

private theorem dec_48 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x8082#16).run m = .ok i48 m := by
  unfold ext_decode_compressed encdec_compressed_backwards i48
  simp (config := {decide := true}) [bne_regidx, zreg, zero_extend, Sail.BitVec.zeroExtend,
    run_andM, run_encdec_reg_ok, Functions.xlen, run_zca_ok m b.bare,
    Sail.BitVec.extractLsb, BitVec.extractLsb]

/-! ## Pure CPU Step Semantics & `SailWalk` -/

private def instRet (i : instruction) : Bool :=
  match i with
  | .Make_instruction_C (.C_JR (.Regidx 1#5)) => true
  | _ => false

private def dataAccessesAt (s : CPU) (i : instruction) : List DataAccess :=
  match i with
  | .Make_instruction_C (.C_LD (0#5, .Cregidx 7#3, .Cregidx 7#3)) =>
      [⟨false, s.reg 15#5, 8⟩]
  | .Make_instruction_L (.LOAD (0#12, .Regidx 16#5, .Regidx 16#5, false, 8)) =>
      [⟨false, s.reg 16#5, 8⟩]
  | .Make_instruction_C (.C_LD (11#5, .Cregidx 2#3, .Cregidx 7#3)) =>
      [⟨false, s.reg 10#5 + 88#64, 8⟩]
  | .Make_instruction_L (.LOAD (88#12, .Regidx 11#5, .Regidx 16#5, false, 8)) =>
      [⟨false, s.reg 11#5 + 88#64, 8⟩]
  | .Make_instruction_C (.C_LD (6#5, .Cregidx 2#3, .Cregidx 7#3)) =>
      [⟨false, s.reg 10#5 + 48#64, 8⟩]
  | .Make_instruction_L (.LOAD (48#12, .Regidx 11#5, .Regidx 16#5, false, 8)) =>
      [⟨false, s.reg 11#5 + 48#64, 8⟩]
  | .Make_instruction_C (.C_LD (11#5, .Cregidx 3#3, .Cregidx 7#3)) =>
      [⟨false, s.reg 11#5 + 88#64, 8⟩]
  | .Make_instruction_L (.LOAD (88#12, .Regidx 10#5, .Regidx 16#5, false, 8)) =>
      [⟨false, s.reg 10#5 + 88#64, 8⟩]
  | .Make_instruction_C (.C_SD (0#5, .Cregidx 4#3, .Cregidx 5#3)) =>
      [⟨true, s.reg 12#5, 8⟩]
  | _ => []

private def cpuStep (s : CPU) (i : instruction) : CPU :=
  match i with
  | .Make_instruction_C (.C_LI (0#6, .Regidx 13#5)) =>
      cpuPut (cpuAdvance s 2) 13#5 0#64
  | .Make_instruction_C (.C_LI (0#6, .Regidx 14#5)) =>
      cpuPut (cpuAdvance s 2) 14#5 0#64
  | .Make_instruction_I (.ITYPE (0x80#12, .Regidx 0#5, .Regidx 7#5, .ADDI)) =>
      cpuPut (cpuAdvance s 4) 7#5 0x80#64
  | .Make_instruction_R (.RTYPE (.Regidx 14#5, .Regidx 10#5, .Regidx 15#5, .ADD)) =>
      cpuPut (cpuAdvance s 4) 15#5 (s.reg 10#5 + s.reg 14#5)
  | .Make_instruction_C (.C_LD (0#5, .Cregidx 7#3, .Cregidx 7#3)) =>
      cpuPut (cpuAdvance s 2) 15#5 (read64Mem s.mem (s.reg 15#5))
  | .Make_instruction_R (.RTYPE (.Regidx 14#5, .Regidx 11#5, .Regidx 16#5, .ADD)) =>
      cpuPut (cpuAdvance s 4) 16#5 (s.reg 11#5 + s.reg 14#5)
  | .Make_instruction_L (.LOAD (0#12, .Regidx 16#5, .Regidx 16#5, false, 8)) =>
      cpuPut (cpuAdvance s 4) 16#5 (read64Mem s.mem (s.reg 16#5))
  | .Make_instruction_B (.BTYPE (12#13, .Regidx 16#5, .Regidx 15#5, .BNE)) =>
      if s.reg 15#5 ≠ s.reg 16#5 then { s with pc := s.pc + 12#64 } else cpuAdvance s 4
  | .Make_instruction_C (.C_ADDI (8#6, .Regidx 14#5)) =>
      cpuPut (cpuAdvance s 2) 14#5 (s.reg 14#5 + 8#64)
  | .Make_instruction_B (.BTYPE (0x1fec#13, .Regidx 7#5, .Regidx 14#5, .BLTU)) =>
      if (s.reg 14#5).toNat < (s.reg 7#5).toNat then { s with pc := s.pc + 0xffffffffffffffec#64 } else cpuAdvance s 4
  | .Make_instruction_C (.C_J 8#11) =>
      { s with pc := s.pc + 16#64 }
  | .Make_instruction_C (.C_LD (11#5, .Cregidx 2#3, .Cregidx 7#3)) =>
      cpuPut (cpuAdvance s 2) 15#5 (read64Mem s.mem (s.reg 10#5 + 88#64))
  | .Make_instruction_L (.LOAD (88#12, .Regidx 11#5, .Regidx 16#5, false, 8)) =>
      cpuPut (cpuAdvance s 4) 16#5 (read64Mem s.mem (s.reg 11#5 + 88#64))
  | .Make_instruction_B (.BTYPE (8#13, .Regidx 16#5, .Regidx 15#5, .BNE)) =>
      if s.reg 15#5 ≠ s.reg 16#5 then { s with pc := s.pc + 8#64 } else cpuAdvance s 4
  | .Make_instruction_C (.C_LI (1#6, .Regidx 13#5)) =>
      cpuPut (cpuAdvance s 2) 13#5 1#64
  | .Make_instruction_C (.C_J 11#11) =>
      { s with pc := s.pc + 22#64 }
  | .Make_instruction_C (.C_LD (6#5, .Cregidx 2#3, .Cregidx 7#3)) =>
      cpuPut (cpuAdvance s 2) 15#5 (read64Mem s.mem (s.reg 10#5 + 48#64))
  | .Make_instruction_L (.LOAD (48#12, .Regidx 11#5, .Regidx 16#5, false, 8)) =>
      cpuPut (cpuAdvance s 4) 16#5 (read64Mem s.mem (s.reg 11#5 + 48#64))
  | .Make_instruction_B (.BTYPE (14#13, .Regidx 16#5, .Regidx 15#5, .BGEU)) =>
      if (s.reg 16#5).toNat ≤ (s.reg 15#5).toNat then { s with pc := s.pc + 14#64 } else cpuAdvance s 4
  | .Make_instruction_C (.C_LD (11#5, .Cregidx 3#3, .Cregidx 7#3)) =>
      cpuPut (cpuAdvance s 2) 15#5 (read64Mem s.mem (s.reg 11#5 + 88#64))
  | .Make_instruction_L (.LOAD (88#12, .Regidx 10#5, .Regidx 16#5, false, 8)) =>
      cpuPut (cpuAdvance s 4) 16#5 (read64Mem s.mem (s.reg 10#5 + 88#64))
  | .Make_instruction_R (.RTYPE (.Regidx 16#5, .Regidx 15#5, .Regidx 13#5, .SLTU)) =>
      cpuPut (cpuAdvance s 4) 13#5 (if (s.reg 15#5).toNat < (s.reg 16#5).toNat then 1#64 else 0#64)
  | .Make_instruction_C (.C_SD (0#5, .Cregidx 4#3, .Cregidx 5#3)) =>
      { cpuAdvance s 2 with mem := store64Mem s.mem (s.reg 12#5) (s.reg 13#5) }
  | .Make_instruction_C (.C_LI (0#6, .Regidx 10#5)) =>
      cpuPut (cpuAdvance s 2) 10#5 0#64
  | .Make_instruction_C (.C_JR (.Regidx 1#5)) =>
      { s with pc := s.reg 1#5 }
  | _ => s

private theorem cpuStep_00 (s : CPU) : cpuStep s i00 = cpuPut (cpuAdvance s 2) 13#5 0#64 := rfl
private theorem cpuStep_02 (s : CPU) : cpuStep s i02 = cpuPut (cpuAdvance s 2) 14#5 0#64 := rfl
private theorem cpuStep_04 (s : CPU) : cpuStep s i04 = cpuPut (cpuAdvance s 4) 7#5 0x80#64 := rfl
private theorem cpuStep_08 (s : CPU) : cpuStep s i08 = cpuPut (cpuAdvance s 4) 15#5 (s.reg 10#5 + s.reg 14#5) := rfl
private theorem cpuStep_0c (s : CPU) : cpuStep s i0c = cpuPut (cpuAdvance s 2) 15#5 (read64Mem s.mem (s.reg 15#5)) := rfl
private theorem cpuStep_0e (s : CPU) : cpuStep s i0e = cpuPut (cpuAdvance s 4) 16#5 (s.reg 11#5 + s.reg 14#5) := rfl
private theorem cpuStep_12 (s : CPU) : cpuStep s i12 = cpuPut (cpuAdvance s 4) 16#5 (read64Mem s.mem (s.reg 16#5)) := rfl
private theorem cpuStep_16 (s : CPU) :
    cpuStep s i16 = if s.reg 15#5 ≠ s.reg 16#5 then { s with pc := s.pc + 12#64 } else cpuAdvance s 4 := rfl
private theorem cpuStep_1a (s : CPU) : cpuStep s i1a = cpuPut (cpuAdvance s 2) 14#5 (s.reg 14#5 + 8#64) := rfl
private theorem cpuStep_1c (s : CPU) :
    cpuStep s i1c = if (s.reg 14#5).toNat < (s.reg 7#5).toNat then { s with pc := s.pc + 0xffffffffffffffec#64 } else cpuAdvance s 4 := rfl
private theorem cpuStep_20 (s : CPU) : cpuStep s i20 = { s with pc := s.pc + 16#64 } := rfl
private theorem cpuStep_22 (s : CPU) : cpuStep s i22 = cpuPut (cpuAdvance s 2) 15#5 (read64Mem s.mem (s.reg 10#5 + 88#64)) := rfl
private theorem cpuStep_24 (s : CPU) : cpuStep s i24 = cpuPut (cpuAdvance s 4) 16#5 (read64Mem s.mem (s.reg 11#5 + 88#64)) := rfl
private theorem cpuStep_28 (s : CPU) :
    cpuStep s i28 = if s.reg 15#5 ≠ s.reg 16#5 then { s with pc := s.pc + 8#64 } else cpuAdvance s 4 := rfl
private theorem cpuStep_2c (s : CPU) : cpuStep s i2c = cpuPut (cpuAdvance s 2) 13#5 1#64 := rfl
private theorem cpuStep_2e (s : CPU) : cpuStep s i2e = { s with pc := s.pc + 22#64 } := rfl
private theorem cpuStep_30 (s : CPU) : cpuStep s i30 = cpuPut (cpuAdvance s 2) 15#5 (read64Mem s.mem (s.reg 10#5 + 48#64)) := rfl
private theorem cpuStep_32 (s : CPU) : cpuStep s i32 = cpuPut (cpuAdvance s 4) 16#5 (read64Mem s.mem (s.reg 11#5 + 48#64)) := rfl
private theorem cpuStep_36 (s : CPU) :
    cpuStep s i36 = if (s.reg 16#5).toNat ≤ (s.reg 15#5).toNat then { s with pc := s.pc + 14#64 } else cpuAdvance s 4 := rfl
private theorem cpuStep_3a (s : CPU) : cpuStep s i3a = cpuPut (cpuAdvance s 2) 15#5 (read64Mem s.mem (s.reg 11#5 + 88#64)) := rfl
private theorem cpuStep_3c (s : CPU) : cpuStep s i3c = cpuPut (cpuAdvance s 4) 16#5 (read64Mem s.mem (s.reg 10#5 + 88#64)) := rfl
private theorem cpuStep_40 (s : CPU) :
    cpuStep s i40 = cpuPut (cpuAdvance s 4) 13#5 (if (s.reg 15#5).toNat < (s.reg 16#5).toNat then 1#64 else 0#64) := rfl
private theorem cpuStep_44 (s : CPU) :
    cpuStep s i44 = { cpuAdvance s 2 with mem := store64Mem s.mem (s.reg 12#5) (s.reg 13#5) } := rfl
private theorem cpuStep_46 (s : CPU) : cpuStep s i46 = cpuPut (cpuAdvance s 2) 10#5 0#64 := rfl
private theorem cpuStep_48 (s : CPU) : cpuStep s i48 = { s with pc := s.reg 1#5 } := rfl

abbrev SailWalk := GenericSailWalk instRet dataAccessesAt cpuStep

private theorem SailWalk.unique {canRead : Addr → Nat → Bool}
    {m m₁' m₂' : SailMachine} {s s₁' s₂' : CPU} {evs₁ evs₂ : List Event}
    (w₁ : SailWalk canRead m s m₁' s₁' evs₁)
    (w₂ : SailWalk canRead m s m₂' s₂' evs₂) :
    m₁' = m₂' ∧ s₁' = s₂' ∧ evs₁ = evs₂ :=
  GenericSailWalk.unique w₁ w₂

def HasImage (e : Env) : Prop :=
  e.textBytes = fetchTextBytes ∧
  e.entryOffset = 0 ∧
  e.view = StateAgrees e.canRead e.sail e.cpu ∧
  e.board = (ScalarBoard e.sail ∧ ∀ q, e.canRead q 1 = true → RAMWindow q 1) ∧
  e.placed = (RAMWindow e.base fetchTextBytes ∧ e.base.toNat % 4 = 0 ∧
    (∀ i < bytes0.size, e.cpu.mem (e.base + BitVec.ofNat 64 i) = linkedByte i)) ∧
  e.imageRead = (∀ q, Within e.base.toNat fetchTextBytes q → e.canRead q 1 = true) ∧
  e.execRun = SailWalk e.canRead

def fixEnv (e : Env) : Prop :=
  HasImage e

def machine : Lantern.Contract.Machine Args :=
  Lantern.Proofs.RISCV64.Contract.machine spec argsList fixEnv

/-! ## Raw reads & exact step model -/

private def rawRead8 (a : Nat) : List Lantern.Reference.Address :=
  (List.range 8).map fun j => addr a + BitVec.ofNat 64 j

private theorem rawRead8_within {base off total : Nat} (hfit : Fits base total)
    (hoff : off + 8 ≤ total) {p : Lantern.Reference.Address}
    (hp : p ∈ rawRead8 (base + off)) : Within base total p := by
  rcases List.mem_map.mp hp with ⟨j, hj, rfl⟩
  have hj8 : j < 8 := List.mem_range.mp hj
  rw [addr_add_nat (base + off) j (by unfold Fits at hfit; omega)]
  have hlt : base + off + j < 2 ^ 64 := by unfold Fits at hfit; omega
  exact ⟨by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega,
         by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega⟩

private theorem rawRead8_mem_within {a : Nat} (hfit : Fits a 8) {p : Lantern.Reference.Address}
    (hp : p ∈ rawRead8 a) : Within a 8 p := by
  simpa using rawRead8_within hfit (off := 0) (by omega) hp

private def loopRawReads (m : Lantern.Reference.Memory) (a : Args) : Nat → Nat → List Lantern.Reference.Address
  | _, 0 => []
  | k, r + 1 =>
    rawRead8 (a.data1 + 8 * k) ++ rawRead8 (a.data2 + 8 * k) ++
      if u64At m (a.data1 + 8 * k) = u64At m (a.data2 + 8 * k) then
        loopRawReads m a (k + 1) r
      else []

private def tail3RawReads (m : Lantern.Reference.Memory) (a : Args) : List Lantern.Reference.Address :=
  rawRead8 (a.data1 + 0x30) ++ rawRead8 (a.data2 + 0x30) ++
    if u64At m (a.data1 + 0x30) < u64At m (a.data2 + 0x30) then
      rawRead8 (a.data2 + 0x58) ++ rawRead8 (a.data1 + 0x58)
    else []

private def postRawReads (m : Lantern.Reference.Memory) (a : Args) : List Lantern.Reference.Address :=
  if wordsEqual m a.data1 a.data2 then tail3RawReads m a
  else
    rawRead8 (a.data1 + 0x58) ++ rawRead8 (a.data2 + 0x58) ++
      if u64At m (a.data1 + 0x58) = u64At m (a.data2 + 0x58) then []
      else tail3RawReads m a

private def expectedRawReads (m : Lantern.Reference.Memory) (a : Args) : List Lantern.Reference.Address :=
  loopRawReads m a 0 16 ++ postRawReads m a

private def loopSteps (m : Lantern.Reference.Memory) (a : Args) : Nat → Nat → Nat
  | _, 0 => 0
  | k, r + 1 =>
    if u64At m (a.data1 + 8 * k) = u64At m (a.data2 + 8 * k) then
      if r = 0 then 8 else 7 + loopSteps m a (k + 1) r
    else 5

private def tail3Steps (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  if u64At m (a.data1 + 0x30) < u64At m (a.data2 + 0x30) then 6 else 3

private def postSteps (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  if wordsEqual m a.data1 a.data2 then tail3Steps m a
  else if u64At m (a.data1 + 0x58) = u64At m (a.data2 + 0x58) then 5
  else 3 + tail3Steps m a

private def expectedSteps (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  3 + loopSteps m a 0 16 + postSteps m a + 3

private theorem readLE_congr_mem (m₁ m₂ : Lantern.Reference.Memory) (x : Nat) :
    ∀ w, (∀ i < w, m₁ (addr (x + i)) = m₂ (addr (x + i))) → readLE m₁ x w = readLE m₂ x w
  | 0, _ => rfl
  | w + 1, h => by
    have h0 : byteAt m₁ x = byteAt m₂ x := by
      unfold byteAt; rw [show x = x + 0 by rfl, h 0 (Nat.zero_lt_succ w)]
    have hrest : readLE m₁ (x + 1) w = readLE m₂ (x + 1) w := by
      apply readLE_congr_mem m₁ m₂ (x + 1) w
      intro i hi
      rw [Nat.add_assoc, Nat.add_comm 1 i, ← Nat.add_assoc]
      exact h (i + 1) (Nat.succ_lt_succ hi)
    simp only [readLE, h0, hrest]

private theorem within_add_off {base off total j : Nat} (hfit : Fits base total)
    (hoff : off + 8 ≤ total) (hj : j < 8) : Within base total (addr (base + off + j)) := by
  unfold Fits at hfit; unfold Within addr
  have hlt : base + off + j < 2 ^ 64 := by omega
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  omega

private theorem within_128 {base off j : Nat} (hfit : Fits base 128)
    (hoff : off + 8 ≤ 128) (hj : j < 8) :
    Within base ATTESTATION_DATA_BYTES (addr (base + off + j)) := by
  change Within base 128 (addr (base + off + j))
  exact within_add_off hfit hoff hj

private theorem u64At_congr_within {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (hagree : ∀ p, spec.readable m₁ a p → m₁ p = m₂ p)
    {base : Nat} (hbase : base = a.data1 ∨ base = a.data2) (hfit : Fits base 128)
    {off : Nat} (hoff : off + 8 ≤ 128) :
    u64At m₁ (base + off) = u64At m₂ (base + off) := by
  apply readLE_congr_mem
  intro i hi
  have hwin : Within base 128 (addr (base + off + i)) := within_add_off hfit hoff hi
  exact hagree (addr (base + off + i)) (by rcases hbase with rfl | rfl; exact Or.inl hwin; exact Or.inr hwin)

private theorem loopRawReads_congr {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (hagree : ∀ p, spec.readable m₁ a p → m₁ p = m₂ p)
    (hfit1 : Fits a.data1 128) (hfit2 : Fits a.data2 128) :
    ∀ k r, k + r ≤ 16 → loopRawReads m₁ a k r = loopRawReads m₂ a k r
  | _, 0, _ => rfl
  | k, r + 1, hkr => by
    have hu1 := u64At_congr_within hagree (Or.inl rfl) hfit1 (off := 8 * k) (by omega)
    have hu2 := u64At_congr_within hagree (Or.inr rfl) hfit2 (off := 8 * k) (by omega)
    simp only [loopRawReads, hu1, hu2]
    split
    · rw [loopRawReads_congr hagree hfit1 hfit2 (k + 1) r (by omega)]
    · rfl

private theorem loopSteps_congr {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (hagree : ∀ p, spec.readable m₁ a p → m₁ p = m₂ p)
    (hfit1 : Fits a.data1 128) (hfit2 : Fits a.data2 128) :
    ∀ k r, k + r ≤ 16 → loopSteps m₁ a k r = loopSteps m₂ a k r
  | _, 0, _ => rfl
  | k, r + 1, hkr => by
    have hu1 := u64At_congr_within hagree (Or.inl rfl) hfit1 (off := 8 * k) (by omega)
    have hu2 := u64At_congr_within hagree (Or.inr rfl) hfit2 (off := 8 * k) (by omega)
    simp only [loopSteps, hu1, hu2]
    split
    · rw [loopSteps_congr hagree hfit1 hfit2 (k + 1) r (by omega)]
    · rfl

private theorem wordsEqual_congr {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (hagree : ∀ p, spec.readable m₁ a p → m₁ p = m₂ p)
    (hfit1 : Fits a.data1 128) (hfit2 : Fits a.data2 128) :
    wordsEqual m₁ a.data1 a.data2 = wordsEqual m₂ a.data1 a.data2 := by
  apply Bool.eq_iff_iff.mpr
  rw [wordsEqual_eq_true_iff, wordsEqual_eq_true_iff]
  constructor <;> intro h i hi
  · have hu1 := u64At_congr_within hagree (Or.inl rfl) hfit1 (off := 8 * i) (by omega)
    have hu2 := u64At_congr_within hagree (Or.inr rfl) hfit2 (off := 8 * i) (by omega)
    rw [← hu1, ← hu2]; exact h i hi
  · have hu1 := u64At_congr_within hagree (Or.inl rfl) hfit1 (off := 8 * i) (by omega)
    have hu2 := u64At_congr_within hagree (Or.inr rfl) hfit2 (off := 8 * i) (by omega)
    rw [hu1, hu2]; exact h i hi

private theorem expectedRawReads_congr {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (hagree : ∀ p, spec.readable m₁ a p → m₁ p = m₂ p)
    (hfit1 : Fits a.data1 128) (hfit2 : Fits a.data2 128) :
    expectedRawReads m₁ a = expectedRawReads m₂ a := by
  have h1 := loopRawReads_congr hagree hfit1 hfit2 0 16 (by omega)
  have hw := wordsEqual_congr hagree hfit1 hfit2
  have hs1 := u64At_congr_within hagree (Or.inl rfl) hfit1 (off := 0x30) (by omega)
  have hs2 := u64At_congr_within hagree (Or.inr rfl) hfit2 (off := 0x30) (by omega)
  have ht1 := u64At_congr_within hagree (Or.inl rfl) hfit1 (off := 0x58) (by omega)
  have ht2 := u64At_congr_within hagree (Or.inr rfl) hfit2 (off := 0x58) (by omega)
  simp only [expectedRawReads, postRawReads, tail3RawReads, h1, hw, hs1, hs2, ht1, ht2]

private theorem expectedSteps_congr {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (hagree : ∀ p, spec.readable m₁ a p → m₁ p = m₂ p)
    (hfit1 : Fits a.data1 128) (hfit2 : Fits a.data2 128) :
    expectedSteps m₁ a = expectedSteps m₂ a := by
  have h1 := loopSteps_congr hagree hfit1 hfit2 0 16 (by omega)
  have hw := wordsEqual_congr hagree hfit1 hfit2
  have hs1 := u64At_congr_within hagree (Or.inl rfl) hfit1 (off := 0x30) (by omega)
  have hs2 := u64At_congr_within hagree (Or.inr rfl) hfit2 (off := 0x30) (by omega)
  have ht1 := u64At_congr_within hagree (Or.inl rfl) hfit1 (off := 0x58) (by omega)
  have ht2 := u64At_congr_within hagree (Or.inr rfl) hfit2 (off := 0x58) (by omega)
  simp only [expectedSteps, postSteps, tail3Steps, h1, hw, hs1, hs2, ht1, ht2]

private theorem loopRawReads_readable {m : Lantern.Reference.Memory} {a : Args}
    (hfit1 : Fits a.data1 128) (hfit2 : Fits a.data2 128) :
    ∀ k r, k + r ≤ 16 → ∀ p ∈ loopRawReads m a k r, spec.readable m a p
  | _, 0, _, _, hp => by simp [loopRawReads] at hp
  | k, r + 1, hkr, p, hp => by
    simp only [loopRawReads, List.mem_append] at hp
    rcases hp with (h1 | h2) | hrest
    · exact Or.inl (rawRead8_within hfit1 (off := 8 * k) (by omega) h1)
    · exact Or.inr (rawRead8_within hfit2 (off := 8 * k) (by omega) h2)
    · split at hrest
      · exact loopRawReads_readable hfit1 hfit2 (k + 1) r (by omega) p hrest
      · simp at hrest

private theorem expectedRawReads_readable {m : Lantern.Reference.Memory} {a : Args}
    (hfit1 : Fits a.data1 128) (hfit2 : Fits a.data2 128)
    {p : Lantern.Reference.Address} (hp : p ∈ expectedRawReads m a) :
    spec.readable m a p := by
  simp only [expectedRawReads, List.mem_append] at hp
  rcases hp with hl | hp
  · exact loopRawReads_readable hfit1 hfit2 0 16 (by omega) p hl
  · have htail : ∀ q ∈ tail3RawReads m a, spec.readable m a q := by
      intro q hq
      simp only [tail3RawReads, List.mem_append] at hq
      rcases hq with (h1 | h2) | h3
      · exact Or.inl (rawRead8_within hfit1 (off := 0x30) (by omega) h1)
      · exact Or.inr (rawRead8_within hfit2 (off := 0x30) (by omega) h2)
      · split at h3
        · rcases List.mem_append.mp h3 with h3a | h3b
          · exact Or.inr (rawRead8_within hfit2 (off := 0x58) (by omega) h3a)
          · exact Or.inl (rawRead8_within hfit1 (off := 0x58) (by omega) h3b)
        · simp at h3
    simp only [postRawReads] at hp
    split at hp
    · exact htail p hp
    · simp only [List.mem_append] at hp
      rcases hp with (h1 | h2) | h3
      · exact Or.inl (rawRead8_within hfit1 (off := 0x58) (by omega) h1)
      · exact Or.inr (rawRead8_within hfit2 (off := 0x58) (by omega) h2)
      · split at h3
        · simp at h3
        · exact htail p h3

private theorem expectedSteps_le_bound {m : Lantern.Reference.Memory} {a : Args} :
    expectedSteps m a ≤ stepBound m a := by
  have hgen : ∀ k r, 0 < r → loopSteps m a k r ≤ 7 * r + 1 := by
    intro k r hr
    induction r generalizing k with
    | zero => omega
    | succ r ih =>
      unfold loopSteps
      split
      · by_cases hr0 : r = 0
        · simp [hr0]
        · have ih' := ih (k + 1) (by omega)
          simp only [hr0, ↓reduceIte]
          omega
      · omega
  by_cases hw : wordsEqual m a.data1 a.data2 = true
  · have h6 := (wordsEqual_eq_true_iff m a.data1 a.data2).mp hw 6 (by decide)
    have h30 : u64At m (a.data1 + 0x30) = u64At m (a.data2 + 0x30) := by simpa using h6
    have hlt_irrefl : ¬(u64At m (a.data1 + 0x30) < u64At m (a.data2 + 0x30)) := by
      rw [h30]; exact Nat.lt_irrefl _
    have hloop := hgen 0 16 (by decide)
    simp only [expectedSteps, postSteps, tail3Steps, hw, hlt_irrefl, ↓reduceIte, stepBound]
    omega
  · have hwf : wordsEqual m a.data1 a.data2 = false := Bool.eq_false_iff.mpr hw
    have hfalse : ∀ k r, k + r = 16 →
        (∃ j, k ≤ j ∧ j < 16 ∧ u64At m (a.data1 + 8 * j) ≠ u64At m (a.data2 + 8 * j)) →
        loopSteps m a k r ≤ 7 * r - 2 := by
      intro k r
      induction r generalizing k with
      | zero => rintro hkr ⟨j, hkj, hj16, _⟩; omega
      | succ r ih =>
        rintro hkr ⟨j, hkj, hj16, hjne⟩
        unfold loopSteps
        split
        · rename_i heq
          have hjne_k : j ≠ k := fun h => hjne (by rw [h]; exact heq)
          have hr_pos : r ≠ 0 := by omega
          have h1 := ih (k + 1) (by omega) ⟨j, by omega, hj16, hjne⟩
          simp only [hr_pos, ↓reduceIte]
          omega
        · omega
    have hex : ∃ j, 0 ≤ j ∧ j < 16 ∧ u64At m (a.data1 + 8 * j) ≠ u64At m (a.data2 + 8 * j) := by
      rcases Classical.em (∃ j, 0 ≤ j ∧ j < 16 ∧ u64At m (a.data1 + 8 * j) ≠ u64At m (a.data2 + 8 * j)) with hex | hnone
      · exact hex
      · exfalso
        have hall : ∀ j < 16, u64At m (a.data1 + 8 * j) = u64At m (a.data2 + 8 * j) := by
          intro j hj
          by_cases h : u64At m (a.data1 + 8 * j) = u64At m (a.data2 + 8 * j)
          · exact h
          · exact absurd ⟨j, Nat.zero_le _, hj, h⟩ hnone
        have ht := (wordsEqual_eq_true_iff m a.data1 a.data2).mpr hall
        rw [ht] at hwf
        cases hwf
    have hloop := hfalse 0 16 (by omega) hex
    simp only [expectedSteps, postSteps, hwf, Bool.false_eq_true, ↓reduceIte, stepBound]
    split
    · omega
    · unfold tail3Steps; split <;> omega

/-! ## Fetch, RAM, and Instruction Execution Helpers -/

private theorem img_read2 {base : Addr} {mem : Lantern.Reference.Memory}
    (himg : ∀ i < bytes0.size, mem (base + BitVec.ofNat 64 i) = linkedByte i)
    (off : Nat) (hoff : off + 2 ≤ bytes0.size) :
    readValue mem (base + BitVec.ofNat 64 off) 2 = lHalf off := by
  simp only [readValue, readValue.eq_1, lHalf]
  have h1 : base + BitVec.ofNat 64 off + 1#64 = base + BitVec.ofNat 64 (off + 1) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [h1, himg (off + 1) (by omega), himg off (by omega)]

private theorem img_read4 {base : Addr} {mem : Lantern.Reference.Memory}
    (himg : ∀ i < bytes0.size, mem (base + BitVec.ofNat 64 i) = linkedByte i)
    (off : Nat) (hoff : off + 4 ≤ bytes0.size) :
    readValue mem (base + BitVec.ofNat 64 off) 4 = lWord off := by
  simp only [readValue, lWord]
  have h1 : base + BitVec.ofNat 64 off + 1#64 = base + BitVec.ofNat 64 (off + 1) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have h2 : base + BitVec.ofNat 64 off + 1#64 + 1#64 = base + BitVec.ofNat 64 (off + 2) := by
    rw [h1, BitVec.add_assoc, ← BitVec.ofNat_add]
  have h3 : base + BitVec.ofNat 64 off + 1#64 + 1#64 + 1#64 = base + BitVec.ofNat 64 (off + 3) := by
    rw [h2, BitVec.add_assoc, ← BitVec.ofNat_add]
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

private theorem fetch_map {canRead : Addr → Nat → Bool}
    (base : Addr) (himgRead : ∀ q, Within base.toNat fetchTextBytes q → canRead q 1 = true)
    (hwin : RAMWindow base fetchTextBytes) (off k : Nat) (hk : off + k ≤ fetchTextBytes) :
    canReadSpan canRead (base + BitVec.ofNat 64 off) k = true := by
  apply canReadSpan_of
  intro j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  apply himgRead
  unfold Within
  have hno := hwin.noWrap
  have hnat : (base + BitVec.ofNat 64 (off + j)).toNat = base.toNat + (off + j) := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off + j < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + (off + j) < 2 ^ 64)]
  rw [hnat]; omega

private theorem pc_mod2 (base : Addr) (hba : base.toNat % 4 = 0) (hwin : RAMWindow base fetchTextBytes)
    (off : Nat) (hoff : off < fetchTextBytes) (heven : off % 2 = 0) :
    (base + BitVec.ofNat 64 off).toNat % 2 = 0 := by
  have hno := hwin.noWrap
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : base.toNat + off < 2 ^ 64)]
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

private theorem access0_of_mod2 {a : Addr} (h : a.toNat % 2 = 0) :
    Sail.BitVec.access a 0 = 0#1 := by
  have h0 : a[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]
    simp [h]
  simp [Sail.BitVec.access, h0]

private theorem mod2_add_even {a b : Addr} (ha : a.toNat % 2 = 0) (hb : b.toNat % 2 = 0) :
    (a + b).toNat % 2 = 0 := by
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64)]
  omega

private theorem run_BTYPE_BLTU (m : SailMachine) (s : CPU) (h : RegistersAgree m s) (board : ScalarBoard m)
    (x y : Reg) (imm : BitVec 13) (himm2 : (imm.signExtend 64).toNat % 2 = 0)
    (hpc2 : s.pc.toNat % 2 = 0) :
    (executeSupported (.Make_instruction_B (.BTYPE (imm, .Regidx y, .Regidx x, .BLTU)))).run m =
      .ok (.Retire_Success ())
        (if (s.reg x).toNat < (s.reg y).toNat then setNextPC m (s.pc + imm.signExtend 64) else m) := by
  have hJump := run_jump_to m (s.pc + imm.signExtend 64)
    board.bare (access0_of_mod2 (mod2_add_even hpc2 himm2))
  change (execute_BTYPE imm (.Regidx y) (.Regidx x) .BLTU).run m = _
  unfold execute_BTYPE
  by_cases hlt : (s.reg x).toNat < (s.reg y).toNat
  · have hz : zopz0zI_u (s.reg x) (s.reg y) = true := by
      simp only [zopz0zI_u, Sail.BitVec.toNatInt]
      exact decide_eq_true (Int.ofNat_lt.mpr hlt)
    simp [hlt, hz, run_readGpr _ _ h, run_readRegister _ h.pc,
      sign_extend, Sail.BitVec.signExtend, hJump]
  · have hz : zopz0zI_u (s.reg x) (s.reg y) = false := by
      simp only [zopz0zI_u, Sail.BitVec.toNatInt]
      exact decide_eq_false (mt Int.ofNat_lt.mp hlt)
    simp [hlt, hz, run_readGpr _ _ h, RETIRE_SUCCESS]

private theorem cpuPut_reg_ne (s : CPU) {r r' : Reg} (h0 : r' ≠ 0#5) (hne : r' ≠ r) (v : Addr) :
    (cpuPut s r v).reg r' = s.reg r' := by
  rw [cpuPut_reg, ite_eq_right (by simpa using h0), ite_eq_right hne]

private theorem cpuPut_reg_eq (s : CPU) {r : Reg} (h0 : r ≠ 0#5) (v : Addr) :
    (cpuPut s r v).reg r = v := by
  rw [cpuPut_reg, ite_eq_right (by simpa using h0), ite_eq_left rfl]

private theorem lp64dPreserved_ne_0 {r : Nat} (hr : r ∈ lp64dPreservedRegs) : BitVec.ofNat 5 r ≠ 0#5 := by
  simp [lp64dPreservedRegs] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
private theorem lp64dPreserved_ne_7 {r : Nat} (hr : r ∈ lp64dPreservedRegs) : BitVec.ofNat 5 r ≠ 7#5 := by
  simp [lp64dPreservedRegs] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
private theorem lp64dPreserved_ne_10 {r : Nat} (hr : r ∈ lp64dPreservedRegs) : BitVec.ofNat 5 r ≠ 10#5 := by
  simp [lp64dPreservedRegs] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
private theorem lp64dPreserved_ne_13 {r : Nat} (hr : r ∈ lp64dPreservedRegs) : BitVec.ofNat 5 r ≠ 13#5 := by
  simp [lp64dPreservedRegs] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
private theorem lp64dPreserved_ne_14 {r : Nat} (hr : r ∈ lp64dPreservedRegs) : BitVec.ofNat 5 r ≠ 14#5 := by
  simp [lp64dPreservedRegs] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
private theorem lp64dPreserved_ne_15 {r : Nat} (hr : r ∈ lp64dPreservedRegs) : BitVec.ofNat 5 r ≠ 15#5 := by
  simp [lp64dPreservedRegs] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
private theorem lp64dPreserved_ne_16 {r : Nat} (hr : r ∈ lp64dPreservedRegs) : BitVec.ofNat 5 r ≠ 16#5 := by
  simp [lp64dPreservedRegs] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private def trackedRegs : List Nat := 1 :: lp64dPreservedRegs
private theorem tracked_ne_0 {r : Nat} (hr : r ∈ trackedRegs) : BitVec.ofNat 5 r ≠ 0#5 := by
  rcases List.mem_cons.mp hr with rfl | hr; decide; exact lp64dPreserved_ne_0 hr
private theorem tracked_ne_7 {r : Nat} (hr : r ∈ trackedRegs) : BitVec.ofNat 5 r ≠ 7#5 := by
  rcases List.mem_cons.mp hr with rfl | hr; decide; exact lp64dPreserved_ne_7 hr
private theorem tracked_ne_10 {r : Nat} (hr : r ∈ trackedRegs) : BitVec.ofNat 5 r ≠ 10#5 := by
  rcases List.mem_cons.mp hr with rfl | hr; decide; exact lp64dPreserved_ne_10 hr
private theorem tracked_ne_13 {r : Nat} (hr : r ∈ trackedRegs) : BitVec.ofNat 5 r ≠ 13#5 := by
  rcases List.mem_cons.mp hr with rfl | hr; decide; exact lp64dPreserved_ne_13 hr
private theorem tracked_ne_14 {r : Nat} (hr : r ∈ trackedRegs) : BitVec.ofNat 5 r ≠ 14#5 := by
  rcases List.mem_cons.mp hr with rfl | hr; decide; exact lp64dPreserved_ne_14 hr
private theorem tracked_ne_15 {r : Nat} (hr : r ∈ trackedRegs) : BitVec.ofNat 5 r ≠ 15#5 := by
  rcases List.mem_cons.mp hr with rfl | hr; decide; exact lp64dPreserved_ne_15 hr
private theorem tracked_ne_16 {r : Nat} (hr : r ∈ trackedRegs) : BitVec.ofNat 5 r ≠ 16#5 := by
  rcases List.mem_cons.mp hr with rfl | hr; decide; exact lp64dPreserved_ne_16 hr

private theorem perm_data_field {canRead : Addr → Nat → Bool} {m : Lantern.Reference.Memory} {a : Args}
    {base : Nat} (hbase : base = a.data1 ∨ base = a.data2) (hfit : Fits base 128)
    (hread : ∀ q, spec.readable m a q → canRead q 1 = true)
    (off : Nat) (hoff : off + 8 ≤ 128) :
    ∀ j < 8, canRead (addr (base + off) + BitVec.ofNat 64 j) 1 = true := by
  intro j hj
  have hsum : base + off + j < 2 ^ 64 := by unfold Fits at hfit; omega
  rw [addr_add_nat (base + off) j hsum]
  apply hread
  have hwin : Within base 128 (addr (base + off + j)) := within_add_off hfit hoff hj
  rcases hbase with rfl | rfl
  · exact Or.inl hwin
  · exact Or.inr hwin

private theorem read64Mem_eq_iff_u64At (mem m : Lantern.Reference.Memory)
    (hm : ∀ p, mem p = m p) {a1 a2 : Nat} (hf1 : Fits a1 8) (hf2 : Fits a2 8) :
    decide (read64Mem mem (addr a1) = read64Mem mem (addr a2)) = decide (u64At m a1 = u64At m a2) := by
  have h1 : (read64Mem mem (addr a1)).toNat = u64At m a1 := by
    rw [show mem = m from funext hm]; exact read64Mem_eq_u64At m a1 hf1
  have h2 : (read64Mem mem (addr a2)).toNat = u64At m a2 := by
    rw [show mem = m from funext hm]; exact read64Mem_eq_u64At m a2 hf2
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, ← h1, ← h2]
  exact ⟨congrArg BitVec.toNat, BitVec.eq_of_toNat_eq⟩

/-! ## Generic Opaque Step Helpers -/

private theorem step_load64 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff4 : off + 4 ≤ bytes0.size) (heven : off % 2 = 0)
    (w : BitVec 32) (hw : lWord off = w) (hnrvc_w : isRVC (lHalf off) = false)
    (imm : BitVec 12) (src dst : Reg) (inst : instruction)
    (hinst : inst = .Make_instruction_L (.LOAD (imm, .Regidx src, .Regidx dst, false, 8)))
    (hdec : (ext_decode w).run m = .ok inst m)
    (fld : Nat) (hfld_fit : Fits fld 8) (hfld_al : fld % 8 = 0)
    (haddr_eq : s.reg src + imm.signExtend 64 = addr fld)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base fetchTextBytes) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < bytes0.size, s.mem (base + BitVec.ofNat 64 i) = linkedByte i)
    (himgRead : ∀ q, Within base.toNat fetchTextBytes q → canRead q 1 = true)
    (hrw : ∀ q, canRead q 1 = true → RAMWindow q 1)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hperm : ∀ j < 8, canRead (addr fld + BitVec.ofNat 64 j) 1 = true) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuPut (cpuAdvance s 4) dst (read64Mem s.mem (addr fld))) := by
  have hsz : bytes0.size = 74 := bytes0_size
  have hfsz : fetchTextBytes = 76 := rfl
  have hpc2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 base hba hwin off (by omega) heven
  have hread4 : readValue s.mem s.pc 4 = w := by rw [hpc, img_read4 himg off hoff4, hw]
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by rw [hpc, img_read2 himg off (by omega), hnrvc_w]
  have hfld_lt : fld < 2 ^ 64 := by unfold Fits at hfld_fit; omega
  have hfld_add8 : fld + 8 ≤ 2 ^ 64 := by unfold Fits at hfld_fit; omega
  have had_lt : (addr fld).toNat + 8 ≤ 2 ^ 64 := by
    rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfld_lt]; exact hfld_add8
  have hwin_fld : RAMWindow (s.reg src + imm.signExtend 64) 8 := by
    rw [haddr_eq]; exact ramWindow8_of had_lt hrw hperm
  have hal_fld : (s.reg src + imm.signExtend 64).toNat % 8 = 0 := by
    rw [haddr_eq, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfld_lt]; exact hfld_al
  have hspan_fld : canReadSpan canRead (s.reg src + imm.signExtend 64) 8 = true := by
    rw [haddr_eq]; exact canReadSpan_of 8 hperm
  have hret := retire_gpr m s hagree hboard 4 inst dst (read64Mem s.mem (addr fld)) (by
    have hbd := hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 4).pc)
    have hrg := hagree.regs.next (cpuAdvance s 4).pc
    have hrm := hagree.ram.of_mem_eq (after := setNextPC m (cpuAdvance s 4).pc) rfl
    have hexec := execute_LOAD8_RAM (setNextPC m (cpuAdvance s 4).pc) s src dst imm
      hbd hrg hrm hwin_fld hal_fld hspan_fld
    rw [hinst]
    simpa [haddr_eq] using hexec)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  exact ⟨m', stepScalar_base m m' s hagree hboard hpc2
    (by rw [hpc]; exact hwin.offset (k := off) (size := 4) (by omega))
    (fun _ => by rw [hpc]; exact fetch_map base himgRead hwin off 4 (by omega))
    (fun _ => by rw [hpc]; exact fetch_map base himgRead hwin off 2 (by omega))
    (fun _ => by rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]; exact fetch_map base himgRead hwin (off + 2) 2 (by omega))
    w hread4 hnrvc inst hdec hm', hb', hag'⟩

private theorem step_c_ld {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff2 : off + 2 ≤ bytes0.size) (heven : off % 2 = 0)
    (h : BitVec 16) (hh : lHalf off = h) (hrvc_h : isRVC h = true)
    (uimm : BitVec 5) (crs1 crd : BitVec 3) (src dst : Reg) (imm : BitVec 12)
    (h1 : creg2reg_idx (.Cregidx crs1) = .Regidx src)
    (h2 : creg2reg_idx (.Cregidx crd) = .Regidx dst)
    (himm : zero_extend (m := 12) (uimm +++ 0b000#3) = imm)
    (inst : instruction)
    (hinst : inst = .Make_instruction_C (.C_LD (uimm, .Cregidx crs1, .Cregidx crd)))
    (hdec : (ext_decode_compressed h).run m = .ok inst m)
    (fld : Nat) (hfld_fit : Fits fld 8) (hfld_al : fld % 8 = 0)
    (haddr_eq : s.reg src + imm.signExtend 64 = addr fld)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base fetchTextBytes) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < bytes0.size, s.mem (base + BitVec.ofNat 64 i) = linkedByte i)
    (himgRead : ∀ q, Within base.toNat fetchTextBytes q → canRead q 1 = true)
    (hrw : ∀ q, canRead q 1 = true → RAMWindow q 1)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hperm : ∀ j < 8, canRead (addr fld + BitVec.ofNat 64 j) 1 = true) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuPut (cpuAdvance s 2) dst (read64Mem s.mem (addr fld))) := by
  have hsz : bytes0.size = 74 := bytes0_size
  have hfsz : fetchTextBytes = 76 := rfl
  have hpc2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 base hba hwin off (by omega) heven
  have hread2 : readValue s.mem s.pc 2 = h := by rw [hpc, img_read2 himg off hoff2, hh]
  have hfld_lt : fld < 2 ^ 64 := by unfold Fits at hfld_fit; omega
  have hfld_add8 : fld + 8 ≤ 2 ^ 64 := by unfold Fits at hfld_fit; omega
  have had_lt : (addr fld).toNat + 8 ≤ 2 ^ 64 := by
    rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfld_lt]; exact hfld_add8
  have hwin_fld : RAMWindow (s.reg src + imm.signExtend 64) 8 := by
    rw [haddr_eq]; exact ramWindow8_of had_lt hrw hperm
  have hal_fld : (s.reg src + imm.signExtend 64).toNat % 8 = 0 := by
    rw [haddr_eq, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfld_lt]; exact hfld_al
  have hspan_fld : canReadSpan canRead (s.reg src + imm.signExtend 64) 8 = true := by
    rw [haddr_eq]; exact canReadSpan_of 8 hperm
  let exp : instruction := .Make_instruction_L (.LOAD (imm, .Regidx src, .Regidx dst, false, 8))
  let next := setNextPC m (cpuAdvance s 2).pc
  have hexpand : (executeSupported inst).run next = .ok (.ExecuteAs exp) next := by
    rw [hinst]
    dsimp only [executeSupported, executeScalar, exp]
    simp [h1, h2, himm]
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next dst (read64Mem s.mem (addr fld))) := by
    have hbd := hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 2).pc)
    have hrg := hagree.regs.next (cpuAdvance s 2).pc
    have hrm := hagree.ram.of_mem_eq (after := next) rfl
    have he := execute_LOAD8_RAM next s src dst imm hbd hrg hrm hwin_fld hal_fld hspan_fld
    simpa [exp, haddr_eq] using he
  obtain ⟨m', hm', hb', hag'⟩ :=
    retire_gpr_expanded m s hagree hboard 2 inst exp dst (read64Mem s.mem (addr fld)) hexpand hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hpc2
    (by rw [hpc]; exact hwin.offset (k := off) (size := 2) (by omega))
    (fun _ => by rw [hpc]; exact hwin.offset (k := off) (size := 4) (by omega))
    (fun _ => by rw [hpc]; exact fetch_map base himgRead hwin off 2 (by omega))
    (fun _ => by rw [hpc]; exact fetch_map base himgRead hwin off 4 (by omega))
    h hread2 hrvc_h inst hdec hm', hb', hag'⟩

/-! ## Per-Instruction Step Lemmas (`step_00` .. `step_48`) -/

private theorem step_c_li {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff2 : off + 2 ≤ bytes0.size) (heven : off % 2 = 0)
    (h : BitVec 16) (hh : lHalf off = h) (hrvc_h : isRVC h = true)
    (imm : BitVec 6) (rd : Reg) (val : Addr)
    (himm : sign_extend (m := 12) imm = imm.signExtend 12)
    (hval : (0#64 : Addr) + (imm.signExtend 12).signExtend 64 = val)
    (hdec : (ext_decode_compressed h).run m = .ok (.Make_instruction_C (.C_LI (imm, .Regidx rd))) m)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base fetchTextBytes) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < bytes0.size, s.mem (base + BitVec.ofNat 64 i) = linkedByte i)
    (himgRead : ∀ q, Within base.toNat fetchTextBytes q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some (.Make_instruction_C (.C_LI (imm, .Regidx rd)))) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuPut (cpuAdvance s 2) rd val) := by
  have hsz : bytes0.size = 74 := bytes0_size
  have hfsz : fetchTextBytes = 76 := rfl
  have hpc2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 base hba hwin off (by omega) heven
  have hread2 : readValue s.mem s.pc 2 = h := by rw [hpc, img_read2 himg off hoff2, hh]
  let ins : instruction := .Make_instruction_C (.C_LI (imm, .Regidx rd))
  let imm12 : BitVec 12 := sign_extend (m := 12) imm
  let exp : instruction := .Make_instruction_I (.ITYPE (imm12, zreg, .Regidx rd, .ADDI))
  let next := setNextPC m (cpuAdvance s 2).pc
  have hexpand : (executeSupported ins).run next = .ok (.ExecuteAs exp) next := by
    dsimp only [executeSupported, executeScalar, ins, exp, imm12]; rfl
  have hexec : (executeSupported exp).run next = .ok (.Retire_Success ()) (writeGpr next rd val) := by
    have hr1 := hagree.regs.next (cpuAdvance s 2).pc
    have h0 : s.reg 0#5 = 0#64 := rfl
    have hz : zreg = .Regidx 0#5 := rfl
    dsimp only [exp]; rw [hz]
    have he := exec_ITYPE next s hr1 imm12 0#5 rd .ADDI
    simpa [h0, imm12, himm, hval] using he
  obtain ⟨m', hm', hb', hag'⟩ := retire_gpr_expanded m s hagree hboard 2 ins exp rd val hexpand hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hpc2
    (by rw [hpc]; exact hwin.offset (k := off) (size := 2) (by omega))
    (fun _ => by rw [hpc]; exact hwin.offset (k := off) (size := 4) (by omega))
    (fun _ => by rw [hpc]; exact fetch_map base himgRead hwin off 2 (by omega))
    (fun _ => by rw [hpc]; exact fetch_map base himgRead hwin off 4 (by omega))
    h hread2 hrvc_h ins hdec hm', hb', hag'⟩

private theorem step_04 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base fetchTextBytes) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < bytes0.size, s.mem (base + BitVec.ofNat 64 i) = linkedByte i)
    (himgRead : ∀ q, Within base.toNat fetchTextBytes q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 0x04) :
    ∃ m', stepScalar.run m = .ok (some i04) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i04) := by
  have hpc2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 base hba hwin 0x04 (by decide) (by decide)
  have hread4 : readValue s.mem s.pc 4 = 0x08000393#32 := by rw [hpc, img_read4 himg 0x04 (by decide), lw_04]
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by rw [hpc, img_read2 himg 0x04 (by decide), not_rvc_04]
  have hret := retire_gpr m s hagree hboard 4 i04 7#5 0x80#64 (by
    have hrg := hagree.regs.next (cpuAdvance s 4).pc
    have h0 : s.reg 0#5 = 0#64 := rfl
    have he := exec_ITYPE (setNextPC m (cpuAdvance s 4).pc) s hrg 0x80#12 0#5 7#5 .ADDI
    simpa [i04, h0] using he)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  refine ⟨m', stepScalar_base m m' s hagree hboard hpc2
    (by rw [hpc]; exact hwin.offset (k := 0x04) (size := 4) (by decide))
    (fun _ => by rw [hpc]; exact fetch_map base himgRead hwin 0x04 4 (by decide))
    (fun _ => by rw [hpc]; exact fetch_map base himgRead hwin 0x04 2 (by decide))
    (fun _ => by rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]; exact fetch_map base himgRead hwin 0x06 2 (by decide))
    0x08000393#32 hread4 hnrvc i04 (dec_04 m hboard) hm', hb', ?_⟩
  rw [cpuStep_04]; exact hag'

private theorem step_rtype {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff4 : off + 4 ≤ bytes0.size) (heven : off % 2 = 0)
    (w : BitVec 32) (hw : lWord off = w) (hnrvc_w : isRVC (lHalf off) = false)
    (rs2 rs1 rd : Reg) (op : rop) (inst : instruction)
    (hinst : inst = .Make_instruction_R (.RTYPE (.Regidx rs2, .Regidx rs1, .Regidx rd, op)))
    (hdec : (ext_decode w).run m = .ok inst m)
    (val : Addr)
    (hval : (match op with
      | .ADD => s.reg rs1 + s.reg rs2
      | .SUB => s.reg rs1 - s.reg rs2
      | .AND => s.reg rs1 &&& s.reg rs2
      | .OR => s.reg rs1 ||| s.reg rs2
      | .XOR => s.reg rs1 ^^^ s.reg rs2
      | .SLT => if (s.reg rs1).toInt < (s.reg rs2).toInt then 1 else 0
      | .SLTU => if (s.reg rs1).toNat < (s.reg rs2).toNat then 1 else 0
      | .SLL => s.reg rs1 <<< ((s.reg rs2).setWidth 6).toNat
      | .SRL => s.reg rs1 >>> ((s.reg rs2).setWidth 6).toNat
      | .SRA => (s.reg rs1).sshiftRight ((s.reg rs2).setWidth 6).toNat) = val)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base fetchTextBytes) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < bytes0.size, s.mem (base + BitVec.ofNat 64 i) = linkedByte i)
    (himgRead : ∀ q, Within base.toNat fetchTextBytes q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuPut (cpuAdvance s 4) rd val) := by
  have hsz : bytes0.size = 74 := bytes0_size
  have hfsz : fetchTextBytes = 76 := rfl
  have hpc2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 base hba hwin off (by omega) heven
  have hread4 : readValue s.mem s.pc 4 = w := by rw [hpc, img_read4 himg off hoff4, hw]
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by rw [hpc, img_read2 himg off (by omega), hnrvc_w]
  have hret := retire_gpr m s hagree hboard 4 inst rd val (by
    have hrg := hagree.regs.next (cpuAdvance s 4).pc
    have he := exec_RTYPE (setNextPC m (cpuAdvance s 4).pc) s hrg rs2 rs1 rd op
    rw [hinst]
    dsimp only at he
    cases op <;> simp only at hval <;> rw [← hval] <;> exact he)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  exact ⟨m', stepScalar_base m m' s hagree hboard hpc2
    (by rw [hpc]; exact hwin.offset (k := off) (size := 4) (by omega))
    (fun _ => by rw [hpc]; exact fetch_map base himgRead hwin off 4 (by omega))
    (fun _ => by rw [hpc]; exact fetch_map base himgRead hwin off 2 (by omega))
    (fun _ => by rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]; exact fetch_map base himgRead hwin (off + 2) 2 (by omega))
    w hread4 hnrvc inst hdec hm', hb', hag'⟩

private theorem step_16 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base fetchTextBytes) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < bytes0.size, s.mem (base + BitVec.ofNat 64 i) = linkedByte i)
    (himgRead : ∀ q, Within base.toNat fetchTextBytes q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 0x16) :
    ∃ m', stepScalar.run m = .ok (some i16) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i16) := by
  have hpc2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 base hba hwin 0x16 (by decide) (by decide)
  have hread4 : readValue s.mem s.pc 4 = 0x01079663#32 := by rw [hpc, img_read4 himg 0x16 (by decide), lw_16]
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by rw [hpc, img_read2 himg 0x16 (by decide), not_rvc_16]
  have himm : ((12#13 : BitVec 13).signExtend 64) = 12#64 := by decide
  have hret := retire_branch m s hagree hboard 4 i16
    (decide (s.reg 15#5 ≠ s.reg 16#5)) (s.pc + 12#64) (by
      have hbd := hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 4).pc)
      have hrg := hagree.regs.next (cpuAdvance s 4).pc
      have hexec := run_BTYPE_BNE (setNextPC m (cpuAdvance s 4).pc) s hrg hbd 15#5 16#5 12#13 (by decide) hpc2
      simpa [i16, himm] using hexec)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  refine ⟨m', stepScalar_base m m' s hagree hboard hpc2
    (by rw [hpc]; exact hwin.offset (k := 0x16) (size := 4) (by decide))
    (fun _ => by rw [hpc]; exact fetch_map base himgRead hwin 0x16 4 (by decide))
    (fun _ => by rw [hpc]; exact fetch_map base himgRead hwin 0x16 2 (by decide))
    (fun _ => by rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]; exact fetch_map base himgRead hwin 0x18 2 (by decide))
    0x01079663#32 hread4 hnrvc i16 (dec_16 m hboard) hm', hb', ?_⟩
  rw [cpuStep_16]
  by_cases hc : s.reg 15#5 = s.reg 16#5
  · have hne : ¬(s.reg 15#5 ≠ s.reg 16#5) := fun h => h hc
    simp only [decide_eq_false hne, Bool.false_eq_true, ↓reduceIte] at hag'
    simp only [hc, ne_eq, not_true_eq_false, ↓reduceIte]; exact hag'
  · simp only [decide_eq_true hc, ↓reduceIte] at hag'
    simp only [hc, ne_eq, not_false_eq_true, ↓reduceIte]; exact hag'

private theorem step_1a {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base fetchTextBytes) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < bytes0.size, s.mem (base + BitVec.ofNat 64 i) = linkedByte i)
    (himgRead : ∀ q, Within base.toNat fetchTextBytes q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 0x1a) :
    ∃ m', stepScalar.run m = .ok (some i1a) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i1a) := by
  have hpc2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 base hba hwin 0x1a (by decide) (by decide)
  have hread2 : readValue s.mem s.pc 2 = 0x0721#16 := by rw [hpc, img_read2 himg 0x1a (by decide), lh_1a]
  let exp : instruction := .Make_instruction_I (.ITYPE (8#12, .Regidx 14#5, .Regidx 14#5, .ADDI))
  let next := setNextPC m (cpuAdvance s 2).pc
  have hexpand : (executeSupported i1a).run next = .ok (.ExecuteAs exp) next := by
    dsimp only [executeSupported, executeScalar, i1a, exp]
    simp [sign_extend, Sail.BitVec.signExtend]
  have hexec : (executeSupported exp).run next = .ok (.Retire_Success ()) (writeGpr next 14#5 (s.reg 14#5 + 8#64)) := by
    have hr1 := hagree.regs.next (cpuAdvance s 2).pc
    dsimp only [exp]
    simpa using exec_ITYPE next s hr1 8#12 14#5 14#5 .ADDI
  obtain ⟨m', hm', hb', hag'⟩ :=
    retire_gpr_expanded m s hagree hboard 2 i1a exp 14#5 (s.reg 14#5 + 8#64) hexpand hexec
  refine ⟨m', stepScalar_rvc m m' s hagree hboard hpc2
    (by rw [hpc]; exact hwin.offset (k := 0x1a) (size := 2) (by decide))
    (fun _ => by rw [hpc]; exact hwin.offset (k := 0x1a) (size := 4) (by decide))
    (fun _ => by rw [hpc]; exact fetch_map base himgRead hwin 0x1a 2 (by decide))
    (fun _ => by rw [hpc]; exact fetch_map base himgRead hwin 0x1a 4 (by decide))
    0x0721#16 hread2 rvc_1a i1a (dec_1a m hboard) hm', hb', ?_⟩
  rw [cpuStep_1a]; exact hag'

private theorem step_1c {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base fetchTextBytes) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < bytes0.size, s.mem (base + BitVec.ofNat 64 i) = linkedByte i)
    (himgRead : ∀ q, Within base.toNat fetchTextBytes q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 0x1c) :
    ∃ m', stepScalar.run m = .ok (some i1c) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i1c) := by
  have hpc2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 base hba hwin 0x1c (by decide) (by decide)
  have hread4 : readValue s.mem s.pc 4 = 0xfe7766e3#32 := by rw [hpc, img_read4 himg 0x1c (by decide), lw_1c]
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by rw [hpc, img_read2 himg 0x1c (by decide), not_rvc_1c]
  have himm : ((0x1fec#13 : BitVec 13).signExtend 64) = 0xffffffffffffffec#64 := by decide
  have hret := retire_branch m s hagree hboard 4 i1c
    (decide ((s.reg 14#5).toNat < (s.reg 7#5).toNat)) (s.pc + 0xffffffffffffffec#64) (by
      have hbd := hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 4).pc)
      have hrg := hagree.regs.next (cpuAdvance s 4).pc
      have hexec := run_BTYPE_BLTU (setNextPC m (cpuAdvance s 4).pc) s hrg hbd 14#5 7#5 0x1fec#13 (by decide) hpc2
      simpa [i1c, himm] using hexec)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  refine ⟨m', stepScalar_base m m' s hagree hboard hpc2
    (by rw [hpc]; exact hwin.offset (k := 0x1c) (size := 4) (by decide))
    (fun _ => by rw [hpc]; exact fetch_map base himgRead hwin 0x1c 4 (by decide))
    (fun _ => by rw [hpc]; exact fetch_map base himgRead hwin 0x1c 2 (by decide))
    (fun _ => by rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]; exact fetch_map base himgRead hwin 0x1e 2 (by decide))
    0xfe7766e3#32 hread4 hnrvc i1c (dec_1c m hboard) hm', hb', ?_⟩
  rw [cpuStep_1c]
  by_cases hc : (s.reg 14#5).toNat < (s.reg 7#5).toNat
  · simp only [decide_eq_true hc, ↓reduceIte] at hag'; simp only [hc, ↓reduceIte]; exact hag'
  · simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte] at hag'; simp only [hc, ↓reduceIte]; exact hag'

private theorem step_c_j {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff2 : off + 2 ≤ bytes0.size) (heven : off % 2 = 0)
    (h : BitVec 16) (hh : lHalf off = h) (hrvc_h : isRVC h = true)
    (imm : BitVec 11) (imm21 : BitVec 21) (disp : Addr)
    (himm21 : sign_extend (m := 21) (imm +++ 0b0#1) = imm21)
    (himm : imm21.signExtend 64 = disp)
    (hdisp2 : disp.toNat % 2 = 0)
    (hdec : (ext_decode_compressed h).run m = .ok (.Make_instruction_C (.C_J imm)) m)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base fetchTextBytes) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < bytes0.size, s.mem (base + BitVec.ofNat 64 i) = linkedByte i)
    (himgRead : ∀ q, Within base.toNat fetchTextBytes q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some (.Make_instruction_C (.C_J imm))) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' { s with pc := s.pc + disp } := by
  have hsz : bytes0.size = 74 := bytes0_size
  have hfsz : fetchTextBytes = 76 := rfl
  have hpc2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 base hba hwin off (by omega) heven
  have hread2 : readValue s.mem s.pc 2 = h := by rw [hpc, img_read2 himg off hoff2, hh]
  let ins : instruction := .Make_instruction_C (.C_J imm)
  let exp : instruction := .Make_instruction_J (.JAL (imm21, zreg))
  let next := setNextPC m (cpuAdvance s 2).pc
  have hexpand : (executeSupported ins).run next = .ok (.ExecuteAs exp) next := by
    dsimp only [executeSupported, executeScalar, ins, exp]
    rw [himm21]; rfl
  have hexec : (executeSupported exp).run next = .ok (.Retire_Success ()) (setNextPC next (s.pc + disp)) := by
    have hb1 := hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 2).pc)
    have hr1 := hagree.regs.next (cpuAdvance s 2).pc
    have he := run_JAL next s hr1 hb1 0#5 imm21 (cpuAdvance s 2).pc
      (lookup_setNextPC m (cpuAdvance s 2).pc) (by simpa [himm] using hdisp2) hpc2
    have hw0 : writeGpr (setNextPC next (s.pc + disp)) 0#5 (s.pc + 2#64) = setNextPC next (s.pc + disp) := rfl
    have hz : zreg = .Regidx 0#5 := rfl
    simpa [exp, hz, himm, hw0] using he
  obtain ⟨m', hm', hb', hag'⟩ := retire_jump_expanded m s hagree hboard 2 ins exp (s.pc + disp) hexpand hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hpc2
    (by rw [hpc]; exact hwin.offset (k := off) (size := 2) (by omega))
    (fun _ => by rw [hpc]; exact hwin.offset (k := off) (size := 4) (by omega))
    (fun _ => by rw [hpc]; exact fetch_map base himgRead hwin off 2 (by omega))
    (fun _ => by rw [hpc]; exact fetch_map base himgRead hwin off 4 (by omega))
    h hread2 hrvc_h ins hdec hm', hb', hag'⟩

private theorem step_28 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base fetchTextBytes) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < bytes0.size, s.mem (base + BitVec.ofNat 64 i) = linkedByte i)
    (himgRead : ∀ q, Within base.toNat fetchTextBytes q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 0x28) :
    ∃ m', stepScalar.run m = .ok (some i28) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i28) := by
  have hpc2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 base hba hwin 0x28 (by decide) (by decide)
  have hread4 : readValue s.mem s.pc 4 = 0x01079463#32 := by rw [hpc, img_read4 himg 0x28 (by decide), lw_28]
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by rw [hpc, img_read2 himg 0x28 (by decide), not_rvc_28]
  have himm : ((8#13 : BitVec 13).signExtend 64) = 8#64 := by decide
  have hret := retire_branch m s hagree hboard 4 i28
    (decide (s.reg 15#5 ≠ s.reg 16#5)) (s.pc + 8#64) (by
      have hbd := hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 4).pc)
      have hrg := hagree.regs.next (cpuAdvance s 4).pc
      have hexec := run_BTYPE_BNE (setNextPC m (cpuAdvance s 4).pc) s hrg hbd 15#5 16#5 8#13 (by decide) hpc2
      simpa [i28, himm] using hexec)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  refine ⟨m', stepScalar_base m m' s hagree hboard hpc2
    (by rw [hpc]; exact hwin.offset (k := 0x28) (size := 4) (by decide))
    (fun _ => by rw [hpc]; exact fetch_map base himgRead hwin 0x28 4 (by decide))
    (fun _ => by rw [hpc]; exact fetch_map base himgRead hwin 0x28 2 (by decide))
    (fun _ => by rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]; exact fetch_map base himgRead hwin 0x2a 2 (by decide))
    0x01079463#32 hread4 hnrvc i28 (dec_28 m hboard) hm', hb', ?_⟩
  rw [cpuStep_28]
  by_cases hc : s.reg 15#5 = s.reg 16#5
  · have hne : ¬(s.reg 15#5 ≠ s.reg 16#5) := fun h => h hc
    simp only [decide_eq_false hne, Bool.false_eq_true, ↓reduceIte] at hag'
    simp only [hc, ne_eq, not_true_eq_false, ↓reduceIte]; exact hag'
  · simp only [decide_eq_true hc, ↓reduceIte] at hag'
    simp only [hc, ne_eq, not_false_eq_true, ↓reduceIte]; exact hag'

private theorem step_36 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base fetchTextBytes) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < bytes0.size, s.mem (base + BitVec.ofNat 64 i) = linkedByte i)
    (himgRead : ∀ q, Within base.toNat fetchTextBytes q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 0x36) :
    ∃ m', stepScalar.run m = .ok (some i36) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i36) := by
  have hpc2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 base hba hwin 0x36 (by decide) (by decide)
  have hread4 : readValue s.mem s.pc 4 = 0x0107f763#32 := by rw [hpc, img_read4 himg 0x36 (by decide), lw_36]
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by rw [hpc, img_read2 himg 0x36 (by decide), not_rvc_36]
  have himm : ((14#13 : BitVec 13).signExtend 64) = 14#64 := by decide
  have hret := retire_branch m s hagree hboard 4 i36
    (decide ((s.reg 16#5).toNat ≤ (s.reg 15#5).toNat)) (s.pc + 14#64) (by
      have hbd := hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 4).pc)
      have hrg := hagree.regs.next (cpuAdvance s 4).pc
      have hexec := run_BTYPE_BGEU (setNextPC m (cpuAdvance s 4).pc) s hrg hbd 15#5 16#5 14#13 (by decide) hpc2
      simpa [i36, himm] using hexec)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  refine ⟨m', stepScalar_base m m' s hagree hboard hpc2
    (by rw [hpc]; exact hwin.offset (k := 0x36) (size := 4) (by decide))
    (fun _ => by rw [hpc]; exact fetch_map base himgRead hwin 0x36 4 (by decide))
    (fun _ => by rw [hpc]; exact fetch_map base himgRead hwin 0x36 2 (by decide))
    (fun _ => by rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]; exact fetch_map base himgRead hwin 0x38 2 (by decide))
    0x0107f763#32 hread4 hnrvc i36 (dec_36 m hboard) hm', hb', ?_⟩
  rw [cpuStep_36]
  by_cases hc : (s.reg 16#5).toNat ≤ (s.reg 15#5).toNat
  · simp only [decide_eq_true hc, ↓reduceIte] at hag'; simp only [hc, ↓reduceIte]; exact hag'
  · simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte] at hag'; simp only [hc, ↓reduceIte]; exact hag'

private theorem step_44 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base fetchTextBytes) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < bytes0.size, s.mem (base + BitVec.ofNat 64 i) = linkedByte i)
    (himgRead : ∀ q, Within base.toNat fetchTextBytes q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 0x44)
    (win_out : RAMWindow (s.reg 12#5) 8)
    (al_out : (s.reg 12#5).toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some i44) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i44) := by
  have hpc2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 base hba hwin 0x44 (by decide) (by decide)
  have hread2 : readValue s.mem s.pc 2 = 0xe214#16 := by rw [hpc, img_read2 himg 0x44 (by decide), lh_44]
  let pc := (cpuAdvance s 2).pc
  let next := setNextPC m pc
  have boardNext := hboard.of_system (SystemRegistersAgree.setNextPC m pc)
  have regsNext := hagree.regs.next pc
  have ramNext := hagree.ram.of_mem_eq (after := next) rfl
  have hexpand : (executeSupported i44).run next =
      .ok (.ExecuteAs (.Make_instruction_S (.STORE (0#12, .Regidx 13#5, .Regidx 12#5, 8)))) next := by
    dsimp only [executeSupported, executeScalar, i44]
    simp [creg2reg_idx, zero_extend, Sail.BitVec.zeroExtend]
  have hwin' : RAMWindow (s.reg 12#5 + (0#12 : BitVec 12).signExtend 64) 8 := by
    simpa using win_out
  have hal' : (s.reg 12#5 + (0#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    simpa using al_out
  obtain ⟨written, hexec, hregs, hram'⟩ :=
    execute_STORE8_RAM next s 13#5 12#5 0#12 boardNext regsNext ramNext hwin' hal'
  let m' := setPC written pc
  have hret : (retireScalar 2 i44).run m = .ok true m' := by
    simp only [retireScalar, run_bind, run_get_arch_pc m s hagree.regs, run_set_next_pc, ← cpuAdvance_pc]
    dsimp only [next, pc] at hexpand hexec
    simp only [hexpand, run_bind, hexec, run_pure]
    dsimp only [m', pc]
    rw [run_tick_pc _ pc (by rw [hregs]; exact lookup_setNextPC m pc)]
  have hboard' : ScalarBoard m' :=
    (boardNext.of_regs_eq hregs).of_system (SystemRegistersAgree.setPC written pc)
  have hmem_eq : (fun p =>
      if p = s.reg 12#5 + (0#12 : BitVec 12).signExtend 64 + 7#64 then (s.reg 13#5).extractLsb' 56 8
      else if p = s.reg 12#5 + (0#12 : BitVec 12).signExtend 64 + 6#64 then (s.reg 13#5).extractLsb' 48 8
      else if p = s.reg 12#5 + (0#12 : BitVec 12).signExtend 64 + 5#64 then (s.reg 13#5).extractLsb' 40 8
      else if p = s.reg 12#5 + (0#12 : BitVec 12).signExtend 64 + 4#64 then (s.reg 13#5).extractLsb' 32 8
      else if p = s.reg 12#5 + (0#12 : BitVec 12).signExtend 64 + 3#64 then (s.reg 13#5).extractLsb' 24 8
      else if p = s.reg 12#5 + (0#12 : BitVec 12).signExtend 64 + 2#64 then (s.reg 13#5).extractLsb' 16 8
      else if p = s.reg 12#5 + (0#12 : BitVec 12).signExtend 64 + 1#64 then (s.reg 13#5).extractLsb' 8 8
      else if p = s.reg 12#5 + (0#12 : BitVec 12).signExtend 64 then (s.reg 13#5).extractLsb' 0 8
      else s.mem p) = store64Mem s.mem (s.reg 12#5) (s.reg 13#5) := by
    funext p
    have h0 : (0#12 : BitVec 12).signExtend 64 = 0#64 := rfl
    simp [h0, store64Mem]
  have hagree' : StateAgrees canRead m' (cpuStep s i44) := by
    rw [cpuStep_44]
    refine ⟨?_, ?_⟩
    · exact ⟨((SailData.RegistersAgree.of_regs_eq regsNext hregs).setPC pc).pc,
        ((SailData.RegistersAgree.of_regs_eq regsNext hregs).setPC pc).gprs⟩
    · rw [← hmem_eq]; exact hram'.of_mem_eq rfl
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hpc2
    (by rw [hpc]; exact hwin.offset (k := 0x44) (size := 2) (by decide))
    (fun _ => by rw [hpc]; exact hwin.offset (k := 0x44) (size := 4) (by decide))
    (fun _ => by rw [hpc]; exact fetch_map base himgRead hwin 0x44 2 (by decide))
    (fun _ => by rw [hpc]; exact fetch_map base himgRead hwin 0x44 4 (by decide))
    0xe214#16 hread2 rvc_44 i44 (dec_44 m hboard) hret, hboard', hagree'⟩

private theorem step_48 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base fetchTextBytes) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < bytes0.size, s.mem (base + BitVec.ofNat 64 i) = linkedByte i)
    (himgRead : ∀ q, Within base.toNat fetchTextBytes q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 0x48)
    (hra2 : (s.reg 1#5).toNat % 2 = 0) :
    ∃ m', stepScalar.run m = .ok (some i48) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i48) := by
  have hpc2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 base hba hwin 0x48 (by decide) (by decide)
  have hread2 : readValue s.mem s.pc 2 = 0x8082#16 := by rw [hpc, img_read2 himg 0x48 (by decide), lh_48]
  let exp : instruction := .Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexpand : (executeSupported i48).run next = .ok (.ExecuteAs exp) next := rfl
  have hexec : (executeSupported exp).run next = .ok (.Retire_Success ()) (setNextPC next (s.reg 1#5)) :=
    run_JALR_zero next s (hagree.regs.next pc')
      (hboard.of_system (SystemRegistersAgree.setNextPC m pc')) 1#5 0#5 pc' (lookup_setNextPC m pc') hra2
  obtain ⟨m', hm', hb', hag'⟩ := retire_jump_expanded m s hagree hboard 2 i48 exp (s.reg 1#5) hexpand hexec
  refine ⟨m', stepScalar_rvc m m' s hagree hboard hpc2
    (by rw [hpc]; exact hwin.offset (k := 0x48) (size := 2) (by decide))
    (fun _ => by rw [hpc]; exact hwin.offset (k := 0x48) (size := 4) (by decide))
    (fun _ => by rw [hpc]; exact fetch_map base himgRead hwin 0x48 2 (by decide))
    (fun _ => by rw [hpc]; exact fetch_map base himgRead hwin 0x48 4 (by decide))
    0x8082#16 hread2 rvc_48 i48 (dec_48 m hboard) hm', hb', ?_⟩
  rw [cpuStep_48]; exact hag'

/-! ## Contract trace helpers -/

private def pubFilter (e : Env) (p : Lantern.Reference.Address) : Bool :=
  !decide (stack e p) && !decide (image e p)

private theorem pubFilter_eq {e₁ e₂ : Env} (hpub : SamePublic e₁ e₂) :
    pubFilter e₁ = pubFilter e₂ := by
  funext p
  rcases hpub with ⟨hb, ht, _, hbd, _, _, hsp, _⟩
  have hsp2 : e₁.cpu.reg 2#5 = e₂.cpu.reg 2#5 := hsp
  simp [pubFilter, stack, image, Within, hb, ht, hbd, hsp2]

private theorem dataBytes_append (e : Env) (w : Bool) (evs₁ evs₂ : List Event) :
    dataBytes e w (evs₁ ++ evs₂) = dataBytes e w evs₁ ++ dataBytes e w evs₂ := by
  simp [dataBytes, List.flatMap_append, List.filter_append]

private theorem dataBytes_eq_nil_of_all (e : Env) (w : Bool) (evs : List Event)
    (h : ∀ ev ∈ evs, ∀ a ∈ ev.accesses, a.write ≠ w) :
    dataBytes e w evs = [] := by
  unfold dataBytes
  rw [List.filter_eq_nil_iff]
  intro p hp
  rw [List.mem_flatMap] at hp
  rcases hp with ⟨acc, hacc, _⟩
  rw [List.mem_filter, List.mem_flatMap] at hacc
  rcases hacc with ⟨⟨ev, hev, ha⟩, hw⟩
  exact absurd (by simp at hw; exact hw) (h ev hev acc ha)

private theorem dataBytes_read8_step (e : Env) (s : CPU) (i : instruction) (b : Nat)
    (hacc : dataAccessesAt s i = [⟨false, addr b, 8⟩]) :
    dataBytes e false [⟨s.pc, s.reg 2#5, dataAccessesAt s i, none⟩] = (rawRead8 b).filter (pubFilter e) ∧
    dataBytes e true [⟨s.pc, s.reg 2#5, dataAccessesAt s i, none⟩] = [] := by
  constructor
  · simp [dataBytes, hacc, DataAccess.addresses, rawRead8]; rfl
  · simp [dataBytes, hacc]

@[simp] private theorem cpuAdvance_reg (s : CPU) (n : Nat) (r : Reg) :
    (cpuAdvance s n).reg r = s.reg r := rfl

@[simp] private theorem cpuSetPC_reg (s : CPU) (p : Addr) (r : Reg) :
    ({ s with pc := p } : CPU).reg r = s.reg r := rfl

private inductive Seg (canRead : Addr → Nat → Bool) :
    SailMachine → CPU → SailMachine → CPU → List Event → Prop
  | nil {m : SailMachine} {s : CPU} :
      Seg canRead m s m s []
  | step {m m1 m' : SailMachine} {s s1 s' : CPU} {i : instruction} {evs : List Event} :
      instRet i = false →
      stepScalar.run m = .ok (some i) m1 →
      s1 = cpuStep s i →
      StateAgrees canRead m1 s1 →
      Seg canRead m1 s1 m' s' evs →
      Seg canRead m s m' s' (⟨s.pc, s.reg 2#5, dataAccessesAt s i, none⟩ :: evs)

private theorem Seg.append {canRead : Addr → Nat → Bool}
    {m₀ m₁ m₂ : SailMachine} {s₀ s₁ s₂ : CPU} {evs₁ evs₂ : List Event}
    (h1 : Seg canRead m₀ s₀ m₁ s₁ evs₁)
    (h2 : Seg canRead m₁ s₁ m₂ s₂ evs₂) :
    Seg canRead m₀ s₀ m₂ s₂ (evs₁ ++ evs₂) := by
  induction h1 with
  | nil => simpa using h2
  | step hnr hstep hs hag _ ih =>
    simpa [List.cons_append] using Seg.step hnr hstep hs hag (ih h2)

private theorem Seg.toWalk {canRead : Addr → Nat → Bool}
    {m₀ m₁ m₂ : SailMachine} {s₀ s₁ s₂ : CPU} {evs₁ evs₂ : List Event}
    (h1 : Seg canRead m₀ s₀ m₁ s₁ evs₁)
    (h2 : SailWalk canRead m₁ s₁ m₂ s₂ evs₂) :
    SailWalk canRead m₀ s₀ m₂ s₂ (evs₁ ++ evs₂) := by
  induction h1 with
  | nil => simpa using h2
  | step hnr hstep hs hag _ ih =>
    simpa [List.cons_append] using GenericSailWalk.step hnr hstep hs hag (ih h2)

/-! ## Loop evaluation (`0x08` .. `0x20`) -/

private theorem eval_loop (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hfit1 : Fits a.data1 128) (hfit2 : Fits a.data2 128)
    (hal1 : a.data1 % 8 = 0) (hal2 : a.data2 % 8 = 0)
    (hwin : RAMWindow e.base fetchTextBytes) (hba : e.base.toNat % 4 = 0)
    (himg : ∀ i < bytes0.size, e.cpu.mem (e.base + BitVec.ofNat 64 i) = linkedByte i)
    (himgRead : ∀ q, Within e.base.toNat fetchTextBytes q → e.canRead q 1 = true)
    (hrw : ∀ q, e.canRead q 1 = true → RAMWindow q 1)
    (hreadPerm : ∀ q, spec.readable m a q → e.canRead q 1 = true)
    (hm : ∀ p, e.cpu.mem p = m p) :
    ∀ r k, k + r = 16 → 0 < r →
      (∀ j < k, u64At m (a.data1 + 8 * j) = u64At m (a.data2 + 8 * j)) →
      ∀ (m_in : SailMachine) (s : CPU),
        ScalarBoard m_in → StateAgrees e.canRead m_in s →
        s.mem = e.cpu.mem →
        s.pc = e.base + BitVec.ofNat 64 0x08 →
        s.reg 10#5 = addr a.data1 → s.reg 11#5 = addr a.data2 →
        s.reg 12#5 = addr a.out → s.reg 13#5 = 0#64 →
        s.reg 14#5 = BitVec.ofNat 64 (8 * k) → s.reg 7#5 = 0x80#64 →
        (∀ p ∈ trackedRegs, s.reg (BitVec.ofNat 5 p) = e.cpu.reg (BitVec.ofNat 5 p)) →
        ∃ m_mid s_mid evs,
          Seg e.canRead m_in s m_mid s_mid evs ∧
          ScalarBoard m_mid ∧ StateAgrees e.canRead m_mid s_mid ∧
          s_mid.mem = e.cpu.mem ∧
          s_mid.pc = e.base + BitVec.ofNat 64 (if wordsEqual m a.data1 a.data2 then 0x30 else 0x22) ∧
          s_mid.reg 10#5 = addr a.data1 ∧ s_mid.reg 11#5 = addr a.data2 ∧
          s_mid.reg 12#5 = addr a.out ∧ s_mid.reg 13#5 = 0#64 ∧
          (∀ p ∈ trackedRegs, s_mid.reg (BitVec.ofNat 5 p) = e.cpu.reg (BitVec.ofNat 5 p)) ∧
          dataBytes e false evs = (loopRawReads m a k r).filter (pubFilter e) ∧
          dataBytes e true evs = [] ∧
          evs.length = loopSteps m a k r ∧
          (∀ ev ∈ evs, ev.sp = e.cpu.reg 2) ∧
          (∀ ev ∈ evs, ev.target = none) := by
  intro r
  induction r with
  | zero => intro _ _ hr0; omega
  | succ r ih =>
    intro k hkr _ hprev m_in s hb hag hsmem hpc hr10 hr11 hr12 hr13 hr14 hr7 hpres
    have hk16 : k < 16 := by omega
    have himg_s : ∀ i < bytes0.size, s.mem (e.base + BitVec.ofNat 64 i) = linkedByte i := by
      simpa [hsmem] using himg
    have hsp_s : s.reg 2#5 = e.cpu.reg 2 := by
      have h2m : 2 ∈ trackedRegs := List.mem_cons_of_mem 1 (by simp [lp64dPreservedRegs])
      exact hpres 2 h2m
    have hfit1k : Fits (a.data1 + 8 * k) 8 := by unfold Fits at hfit1 ⊢; omega
    have hfit2k : Fits (a.data2 + 8 * k) 8 := by unfold Fits at hfit2 ⊢; omega
    have hal1k : (a.data1 + 8 * k) % 8 = 0 := by omega
    have hal2k : (a.data2 + 8 * k) % 8 = 0 := by omega
    have had1_eq : addr a.data1 + BitVec.ofNat 64 (8 * k) = addr (a.data1 + 8 * k) :=
      addr_add_nat a.data1 (8 * k) (by unfold Fits at hfit1; omega)
    have had2_eq : addr a.data2 + BitVec.ofNat 64 (8 * k) = addr (a.data2 + 8 * k) :=
      addr_add_nat a.data2 (8 * k) (by unfold Fits at hfit2; omega)
    -- 0x08: add a5, a0, a4
    obtain ⟨m1, hm1, hb1, hag1⟩ := step_rtype m_in s e.base 0x08 (by decide) (by decide)
      0x00e507b3#32 lw_08 not_rvc_08 14#5 10#5 15#5 .ADD i08 rfl (dec_08 m_in hb)
      (addr (a.data1 + 8 * k)) (by simp [hr10, hr14, had1_eq])
      hag hb hwin hba himg_s himgRead hpc
    let s1 := cpuStep s i08
    have hs1_def : s1 = cpuPut (cpuAdvance s 4) 15#5 (addr (a.data1 + 8 * k)) := by
      dsimp only [s1]; rw [cpuStep_08, hr10, hr14, had1_eq]
    have hs1_mem : s1.mem = e.cpu.mem := by rw [hs1_def]; exact hsmem
    have himg1 : ∀ i < bytes0.size, s1.mem (e.base + BitVec.ofNat 64 i) = linkedByte i := by
      simpa [hs1_mem] using himg
    have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 0x0c := by
      rw [hs1_def, cpuPut_pc, cpuAdvance_pc, hpc]; rw [BitVec.add_assoc]; first | rfl | (congr 1; decide)
    have hs1_r10 : s1.reg 10#5 = addr a.data1 := by rw [hs1_def, cpuPut_reg_ne _ (by decide) (by decide)]; exact hr10
    have hs1_r11 : s1.reg 11#5 = addr a.data2 := by rw [hs1_def, cpuPut_reg_ne _ (by decide) (by decide)]; exact hr11
    have hs1_r12 : s1.reg 12#5 = addr a.out := by rw [hs1_def, cpuPut_reg_ne _ (by decide) (by decide)]; exact hr12
    have hs1_r13 : s1.reg 13#5 = 0#64 := by rw [hs1_def, cpuPut_reg_ne _ (by decide) (by decide)]; exact hr13
    have hs1_r14 : s1.reg 14#5 = BitVec.ofNat 64 (8 * k) := by rw [hs1_def, cpuPut_reg_ne _ (by decide) (by decide)]; exact hr14
    have hs1_r7  : s1.reg 7#5 = 0x80#64 := by rw [hs1_def, cpuPut_reg_ne _ (by decide) (by decide)]; exact hr7
    have hs1_r15 : s1.reg 15#5 = addr (a.data1 + 8 * k) := by rw [hs1_def, cpuPut_reg_eq _ (by decide)]
    have hs1_sp : s1.reg 2#5 = e.cpu.reg 2 := by rw [hs1_def, cpuPut_reg_ne _ (by decide) (by decide)]; exact hsp_s
    have hag1' : StateAgrees e.canRead m1 s1 := by rw [hs1_def]; exact hag1
    -- 0x0c: c.ld a5, 0(a5)
    obtain ⟨m2, hm2, hb2, hag2⟩ := step_c_ld m1 s1 e.base 0x0c (by decide) (by decide)
      0x639c#16 lh_0c rvc_0c 0#5 7#3 7#3 15#5 15#5 0#12 rfl rfl (by decide) i0c rfl (dec_0c m1 hb1)
      (a.data1 + 8 * k) hfit1k hal1k (by simp [hs1_r15]) hag1' hb1 hwin hba himg1 himgRead hrw hs1_pc
      (perm_data_field (Or.inl rfl) hfit1 hreadPerm (8 * k) (by omega))
    let s2 := cpuStep s1 i0c
    have hs2_def : s2 = cpuPut (cpuAdvance s1 2) 15#5 (read64Mem e.cpu.mem (addr (a.data1 + 8 * k))) := by
      dsimp only [s2]; rw [cpuStep_0c, hs1_r15, hs1_mem]
    have hs2_mem : s2.mem = e.cpu.mem := by rw [hs2_def]; exact hs1_mem
    have himg2 : ∀ i < bytes0.size, s2.mem (e.base + BitVec.ofNat 64 i) = linkedByte i := by
      simpa [hs2_mem] using himg
    have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 0x0e := by
      rw [hs2_def, cpuPut_pc, cpuAdvance_pc, hs1_pc]; rw [BitVec.add_assoc]; first | rfl | (congr 1; decide)
    have hs2_r10 : s2.reg 10#5 = addr a.data1 := by rw [hs2_def, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs1_r10
    have hs2_r11 : s2.reg 11#5 = addr a.data2 := by rw [hs2_def, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs1_r11
    have hs2_r12 : s2.reg 12#5 = addr a.out := by rw [hs2_def, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs1_r12
    have hs2_r13 : s2.reg 13#5 = 0#64 := by rw [hs2_def, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs1_r13
    have hs2_r14 : s2.reg 14#5 = BitVec.ofNat 64 (8 * k) := by rw [hs2_def, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs1_r14
    have hs2_r7  : s2.reg 7#5 = 0x80#64 := by rw [hs2_def, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs1_r7
    have hs2_r15 : s2.reg 15#5 = read64Mem e.cpu.mem (addr (a.data1 + 8 * k)) := by rw [hs2_def, cpuPut_reg_eq _ (by decide)]
    have hs2_sp : s2.reg 2#5 = e.cpu.reg 2 := by rw [hs2_def, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs1_sp
    have hag2' : StateAgrees e.canRead m2 s2 := by
      have hr : cpuStep s1 i0c = cpuPut (cpuAdvance s1 2) 15#5 (read64Mem s1.mem (addr (a.data1 + 8 * k))) := by
        rw [cpuStep_0c, hs1_r15]
      rw [show s2 = cpuStep s1 i0c from rfl, hr]; exact hag2
    -- 0x0e: add a6, a1, a4
    obtain ⟨m3, hm3, hb3, hag3⟩ := step_rtype m2 s2 e.base 0x0e (by decide) (by decide)
      0x00e58833#32 lw_0e not_rvc_0e 14#5 11#5 16#5 .ADD i0e rfl (dec_0e m2 hb2)
      (addr (a.data2 + 8 * k)) (by simp [hs2_r11, hs2_r14, had2_eq])
      hag2' hb2 hwin hba himg2 himgRead hs2_pc
    let s3 := cpuStep s2 i0e
    have hs3_def : s3 = cpuPut (cpuAdvance s2 4) 16#5 (addr (a.data2 + 8 * k)) := by
      dsimp only [s3]; rw [cpuStep_0e, hs2_r11, hs2_r14, had2_eq]
    have hs3_mem : s3.mem = e.cpu.mem := by rw [hs3_def]; exact hs2_mem
    have himg3 : ∀ i < bytes0.size, s3.mem (e.base + BitVec.ofNat 64 i) = linkedByte i := by
      simpa [hs3_mem] using himg
    have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 0x12 := by
      rw [hs3_def, cpuPut_pc, cpuAdvance_pc, hs2_pc]; rw [BitVec.add_assoc]; first | rfl | (congr 1; decide)
    have hs3_r10 : s3.reg 10#5 = addr a.data1 := by rw [hs3_def, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs2_r10
    have hs3_r11 : s3.reg 11#5 = addr a.data2 := by rw [hs3_def, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs2_r11
    have hs3_r12 : s3.reg 12#5 = addr a.out := by rw [hs3_def, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs2_r12
    have hs3_r13 : s3.reg 13#5 = 0#64 := by rw [hs3_def, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs2_r13
    have hs3_r14 : s3.reg 14#5 = BitVec.ofNat 64 (8 * k) := by rw [hs3_def, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs2_r14
    have hs3_r7  : s3.reg 7#5 = 0x80#64 := by rw [hs3_def, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs2_r7
    have hs3_r15 : s3.reg 15#5 = read64Mem e.cpu.mem (addr (a.data1 + 8 * k)) := by
      rw [hs3_def, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs2_r15
    have hs3_r16 : s3.reg 16#5 = addr (a.data2 + 8 * k) := by rw [hs3_def, cpuPut_reg_eq _ (by decide)]
    have hs3_sp : s3.reg 2#5 = e.cpu.reg 2 := by rw [hs3_def, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs2_sp
    have hag3' : StateAgrees e.canRead m3 s3 := by rw [hs3_def]; exact hag3
    -- 0x12: ld a6, 0(a6)
    obtain ⟨m4, hm4, hb4, hag4⟩ := step_load64 m3 s3 e.base 0x12 (by decide) (by decide)
      0x00083803#32 lw_12 not_rvc_12 0#12 16#5 16#5 i12 rfl (dec_12 m3 hb3)
      (a.data2 + 8 * k) hfit2k hal2k (by simp [hs3_r16]) hag3' hb3 hwin hba himg3 himgRead hrw hs3_pc
      (perm_data_field (Or.inr rfl) hfit2 hreadPerm (8 * k) (by omega))
    let s4 := cpuStep s3 i12
    have hs4_def : s4 = cpuPut (cpuAdvance s3 4) 16#5 (read64Mem e.cpu.mem (addr (a.data2 + 8 * k))) := by
      dsimp only [s4]; rw [cpuStep_12, hs3_r16, hs3_mem]
    have hs4_mem : s4.mem = e.cpu.mem := by rw [hs4_def]; exact hs3_mem
    have himg4 : ∀ i < bytes0.size, s4.mem (e.base + BitVec.ofNat 64 i) = linkedByte i := by
      simpa [hs4_mem] using himg
    have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 0x16 := by
      rw [hs4_def, cpuPut_pc, cpuAdvance_pc, hs3_pc]; rw [BitVec.add_assoc]; first | rfl | (congr 1; decide)
    have hs4_r10 : s4.reg 10#5 = addr a.data1 := by rw [hs4_def, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs3_r10
    have hs4_r11 : s4.reg 11#5 = addr a.data2 := by rw [hs4_def, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs3_r11
    have hs4_r12 : s4.reg 12#5 = addr a.out := by rw [hs4_def, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs3_r12
    have hs4_r13 : s4.reg 13#5 = 0#64 := by rw [hs4_def, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs3_r13
    have hs4_r14 : s4.reg 14#5 = BitVec.ofNat 64 (8 * k) := by rw [hs4_def, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs3_r14
    have hs4_r7  : s4.reg 7#5 = 0x80#64 := by rw [hs4_def, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs3_r7
    have hs4_r15 : s4.reg 15#5 = read64Mem e.cpu.mem (addr (a.data1 + 8 * k)) := by
      rw [hs4_def, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs3_r15
    have hs4_r16 : s4.reg 16#5 = read64Mem e.cpu.mem (addr (a.data2 + 8 * k)) := by
      rw [hs4_def, cpuPut_reg_eq _ (by decide)]
    have hs4_sp : s4.reg 2#5 = e.cpu.reg 2 := by rw [hs4_def, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs3_sp
    have hag4' : StateAgrees e.canRead m4 s4 := by
      have hr : cpuStep s3 i12 = cpuPut (cpuAdvance s3 4) 16#5 (read64Mem s3.mem (addr (a.data2 + 8 * k))) := by
        rw [cpuStep_12, hs3_r16]
      rw [show s4 = cpuStep s3 i12 from rfl, hr]; exact hag4
    -- 0x16: bne a5, a6, 0x22
    obtain ⟨m5, hm5, hb5, hag5⟩ := step_16 m4 s4 e.base hag4' hb4 hwin hba himg4 himgRead hs4_pc
    let s5 := cpuStep s4 i16
    have hs5_sp : s5.reg 2#5 = e.cpu.reg 2 := by
      change (cpuStep s4 i16).reg 2#5 = e.cpu.reg 2
      rw [cpuStep_16]
      by_cases hc : s4.reg 15#5 ≠ s4.reg 16#5
      · rw [ite_eq_left hc]; exact hs4_sp
      · rw [ite_eq_right hc, cpuAdvance_reg]; exact hs4_sp
    have hs5_pres : ∀ p ∈ trackedRegs, s5.reg (BitVec.ofNat 5 p) = e.cpu.reg (BitVec.ofNat 5 p) := by
      intro p hp
      change (cpuStep s4 i16).reg (BitVec.ofNat 5 p) = e.cpu.reg (BitVec.ofNat 5 p)
      rw [cpuStep_16]
      have hne0 := tracked_ne_0 hp
      have hne15 := tracked_ne_15 hp
      have hne16 := tracked_ne_16 hp
      have h4p : s4.reg (BitVec.ofNat 5 p) = e.cpu.reg (BitVec.ofNat 5 p) := by
        rw [hs4_def, cpuPut_reg_ne _ hne0 hne16, cpuAdvance_reg,
          hs3_def, cpuPut_reg_ne _ hne0 hne16, cpuAdvance_reg,
          hs2_def, cpuPut_reg_ne _ hne0 hne15, cpuAdvance_reg,
          hs1_def, cpuPut_reg_ne _ hne0 hne15, cpuAdvance_reg]
        exact hpres p hp
      by_cases hc : s4.reg 15#5 ≠ s4.reg 16#5
      · rw [ite_eq_left hc]; exact h4p
      · rw [ite_eq_right hc, cpuAdvance_reg]; exact h4p
    have heq_iff : (s4.reg 15#5 = s4.reg 16#5) ↔ (u64At m (a.data1 + 8 * k) = u64At m (a.data2 + 8 * k)) := by
      have hd := read64Mem_eq_iff_u64At e.cpu.mem m hm hfit1k hfit2k
      rw [hs4_r15, hs4_r16]
      simpa [decide_eq_true_eq] using Bool.eq_iff_iff.mp hd
    let ev08 : Event := ⟨s.pc, s.reg 2#5, dataAccessesAt s i08, none⟩
    let ev0c : Event := ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 i0c, none⟩
    let ev0e : Event := ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 i0e, none⟩
    let ev12 : Event := ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 i12, none⟩
    let ev16 : Event := ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 i16, none⟩
    have hdb_c1 : dataBytes e false [ev0c] =
        (rawRead8 (a.data1 + 8 * k)).filter (pubFilter e) ∧
        dataBytes e true [ev0c] = [] :=
      dataBytes_read8_step e s1 i0c (a.data1 + 8 * k) (by simp [dataAccessesAt, hs1_r15])
    have hdb_l3 : dataBytes e false [ev12] =
        (rawRead8 (a.data2 + 8 * k)).filter (pubFilter e) ∧
        dataBytes e true [ev12] = [] :=
      dataBytes_read8_step e s3 i12 (a.data2 + 8 * k) (by simp [dataAccessesAt, hs3_r16])
    have hdb_nil_08 : ∀ w, dataBytes e w [ev08] = [] := fun w =>
      dataBytes_eq_nil_of_all e w _ (by simp [ev08, dataAccessesAt])
    have hdb_nil_0e : ∀ w, dataBytes e w [ev0e] = [] := fun w =>
      dataBytes_eq_nil_of_all e w _ (by simp [ev0e, dataAccessesAt])
    have hdb_nil_16 : ∀ w, dataBytes e w [ev16] = [] := fun w =>
      dataBytes_eq_nil_of_all e w _ (by simp [ev16, dataAccessesAt])
    let seg5 : Seg e.canRead m_in s m5 s5 [ev08, ev0c, ev0e, ev12, ev16] :=
      Seg.step rfl hm1 rfl hag1'
        (Seg.step rfl hm2 rfl hag2'
          (Seg.step rfl hm3 rfl hag3'
            (Seg.step rfl hm4 rfl hag4'
              (Seg.step rfl hm5 rfl hag5 Seg.nil))))
    by_cases hwd : u64At m (a.data1 + 8 * k) = u64At m (a.data2 + 8 * k)
    · have hrs_eq : s4.reg 15#5 = s4.reg 16#5 := heq_iff.mpr hwd
      have hs5_def : s5 = cpuAdvance s4 4 := by
        dsimp only [s5]; rw [cpuStep_16, ite_eq_right (fun h => h hrs_eq)]
      have hs5_mem : s5.mem = e.cpu.mem := by rw [hs5_def]; exact hs4_mem
      have himg5 : ∀ i < bytes0.size, s5.mem (e.base + BitVec.ofNat 64 i) = linkedByte i := by
        simpa [hs5_mem] using himg
      have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 0x1a := by
        rw [hs5_def, cpuAdvance_pc, hs4_pc]; rw [BitVec.add_assoc]; first | rfl | (congr 1; decide)
      have hs5_r10 : s5.reg 10#5 = addr a.data1 := by rw [hs5_def, cpuAdvance_reg]; exact hs4_r10
      have hs5_r11 : s5.reg 11#5 = addr a.data2 := by rw [hs5_def, cpuAdvance_reg]; exact hs4_r11
      have hs5_r12 : s5.reg 12#5 = addr a.out := by rw [hs5_def, cpuAdvance_reg]; exact hs4_r12
      have hs5_r13 : s5.reg 13#5 = 0#64 := by rw [hs5_def, cpuAdvance_reg]; exact hs4_r13
      have hs5_r14 : s5.reg 14#5 = BitVec.ofNat 64 (8 * k) := by rw [hs5_def, cpuAdvance_reg]; exact hs4_r14
      have hs5_r7  : s5.reg 7#5 = 0x80#64 := by rw [hs5_def, cpuAdvance_reg]; exact hs4_r7
      -- 0x1a: c.addi a4, 8
      obtain ⟨m6, hm6, hb6, hag6⟩ := step_1a m5 s5 e.base hag5 hb5 hwin hba himg5 himgRead hs5_pc
      let s6 := cpuStep s5 i1a
      have hs6_def : s6 = cpuPut (cpuAdvance s5 2) 14#5 (BitVec.ofNat 64 (8 * (k + 1))) := by
        have hadd : BitVec.ofNat 64 (8 * k) + 8#64 = BitVec.ofNat 64 (8 * (k + 1)) := by
          apply BitVec.eq_of_toNat_eq
          simp [BitVec.toNat_add, BitVec.toNat_ofNat]
          omega
        dsimp only [s6]; rw [cpuStep_1a, hs5_r14, hadd]
      have hs6_mem : s6.mem = e.cpu.mem := by rw [hs6_def]; exact hs5_mem
      have himg6 : ∀ i < bytes0.size, s6.mem (e.base + BitVec.ofNat 64 i) = linkedByte i := by
        simpa [hs6_mem] using himg
      have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 0x1c := by
        rw [hs6_def, cpuPut_pc, cpuAdvance_pc, hs5_pc]; rw [BitVec.add_assoc]; first | rfl | (congr 1; decide)
      have hs6_r10 : s6.reg 10#5 = addr a.data1 := by rw [hs6_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs5_r10
      have hs6_r11 : s6.reg 11#5 = addr a.data2 := by rw [hs6_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs5_r11
      have hs6_r12 : s6.reg 12#5 = addr a.out := by rw [hs6_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs5_r12
      have hs6_r13 : s6.reg 13#5 = 0#64 := by rw [hs6_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs5_r13
      have hs6_r14 : s6.reg 14#5 = BitVec.ofNat 64 (8 * (k + 1)) := by rw [hs6_def, cpuPut_reg_eq _ (by decide)]
      have hs6_r7  : s6.reg 7#5 = 0x80#64 := by rw [hs6_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs5_r7
      have hs6_sp  : s6.reg 2#5 = e.cpu.reg 2 := by rw [hs6_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs5_sp
      have hs6_pres : ∀ p ∈ trackedRegs, s6.reg (BitVec.ofNat 5 p) = e.cpu.reg (BitVec.ofNat 5 p) := by
        intro p hp
        rw [hs6_def, cpuPut_reg_ne _ (tracked_ne_0 hp) (tracked_ne_14 hp), cpuAdvance_reg]
        exact hs5_pres p hp
      -- 0x1c: bltu a4, t2, 0x08
      obtain ⟨m7, hm7, hb7, hag7⟩ := step_1c m6 s6 e.base hag6 hb6 hwin hba himg6 himgRead hs6_pc
      let s7 := cpuStep s6 i1c
      have hs7_sp : s7.reg 2#5 = e.cpu.reg 2 := by
        change (cpuStep s6 i1c).reg 2#5 = e.cpu.reg 2
        rw [cpuStep_1c]
        by_cases hc : (s6.reg 14#5).toNat < (s6.reg 7#5).toNat
        · rw [ite_eq_left hc, cpuSetPC_reg]; exact hs6_sp
        · rw [ite_eq_right hc, cpuAdvance_reg]; exact hs6_sp
      have hs7_pres : ∀ p ∈ trackedRegs, s7.reg (BitVec.ofNat 5 p) = e.cpu.reg (BitVec.ofNat 5 p) := by
        intro p hp
        change (cpuStep s6 i1c).reg (BitVec.ofNat 5 p) = e.cpu.reg (BitVec.ofNat 5 p)
        rw [cpuStep_1c]
        by_cases hc : (s6.reg 14#5).toNat < (s6.reg 7#5).toNat
        · rw [ite_eq_left hc, cpuSetPC_reg]; exact hs6_pres p hp
        · rw [ite_eq_right hc, cpuAdvance_reg]; exact hs6_pres p hp
      let ev1a : Event := ⟨s5.pc, s5.reg 2#5, dataAccessesAt s5 i1a, none⟩
      let ev1c : Event := ⟨s6.pc, s6.reg 2#5, dataAccessesAt s6 i1c, none⟩
      have hdb_nil_1a : ∀ w, dataBytes e w [ev1a] = [] := fun w =>
        dataBytes_eq_nil_of_all e w _ (by simp [ev1a, dataAccessesAt])
      have hdb_nil_1c : ∀ w, dataBytes e w [ev1c] = [] := fun w =>
        dataBytes_eq_nil_of_all e w _ (by simp [ev1c, dataAccessesAt])
      have hlt_iff : ((s6.reg 14#5).toNat < (s6.reg 7#5).toNat) ↔ (r ≠ 0) := by
        rw [hs6_r14, hs6_r7, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 * (k + 1) < 2 ^ 64)]
        change 8 * (k + 1) < 0x80 ↔ r ≠ 0
        omega
      by_cases hr0 : r = 0
      · subst hr0
        have hk15 : k = 15 := by omega
        have hall : ∀ j < 16, u64At m (a.data1 + 8 * j) = u64At m (a.data2 + 8 * j) := by
          intro j hj
          by_cases hjk : j < k
          · exact hprev j hjk
          · have hjeq : j = k := by omega
            subst hjeq; exact hwd
        have hweq : wordsEqual m a.data1 a.data2 = true :=
          (wordsEqual_eq_true_iff m a.data1 a.data2).mpr hall
        have hnlt : ¬((s6.reg 14#5).toNat < (s6.reg 7#5).toNat) := by
          rw [hlt_iff]; simp
        have hs7_def : s7 = cpuAdvance s6 4 := by dsimp only [s7]; rw [cpuStep_1c, ite_eq_right hnlt]
        have hs7_mem : s7.mem = e.cpu.mem := by rw [hs7_def]; exact hs6_mem
        have himg7 : ∀ i < bytes0.size, s7.mem (e.base + BitVec.ofNat 64 i) = linkedByte i := by
          simpa [hs7_mem] using himg
        have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 0x20 := by
          rw [hs7_def, cpuAdvance_pc, hs6_pc]; rw [BitVec.add_assoc]; first | rfl | (congr 1; decide)
        -- 0x20: c.j 0x30
        obtain ⟨m8, hm8, hb8, hag8⟩ := step_c_j m7 s7 e.base 0x20 (by decide) (by decide)
          0xa801#16 lh_20 rvc_20 8#11 16#21 16#64 (by decide) (by decide) (by decide) (dec_20 m7 hb7)
          hag7 hb7 hwin hba himg7 himgRead hs7_pc
        let s8 := cpuStep s7 i20
        have hs8_def : s8 = { s7 with pc := s7.pc + 16#64 } := cpuStep_20 s7
        have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 0x30 := by
          rw [hs8_def, hs7_pc]; rw [BitVec.add_assoc]; first | rfl | (congr 1; decide)
        let ev20 : Event := ⟨s7.pc, s7.reg 2#5, dataAccessesAt s7 i20, none⟩
        have hdb_nil_20 : ∀ w, dataBytes e w [ev20] = [] := fun w =>
          dataBytes_eq_nil_of_all e w _ (by simp [ev20, dataAccessesAt])
        let seg8 := seg5.append (Seg.step rfl hm6 rfl hag6 (Seg.step rfl hm7 rfl hag7 (Seg.step rfl hm8 rfl hag8 Seg.nil)))
        refine ⟨m8, s8, [ev08, ev0c, ev0e, ev12, ev16, ev1a, ev1c, ev20], seg8, hb8, hag8,
          hs7_mem, by rw [hweq]; simp [hs8_pc],
          by rw [hs8_def, cpuSetPC_reg, hs7_def, cpuAdvance_reg]; exact hs6_r10,
          by rw [hs8_def, cpuSetPC_reg, hs7_def, cpuAdvance_reg]; exact hs6_r11,
          by rw [hs8_def, cpuSetPC_reg, hs7_def, cpuAdvance_reg]; exact hs6_r12,
          by rw [hs8_def, cpuSetPC_reg, hs7_def, cpuAdvance_reg]; exact hs6_r13,
          fun p hp => by rw [hs8_def, cpuSetPC_reg]; exact hs7_pres p hp, ?_, ?_, ?_, ?_, ?_⟩
        · have hsplit : [ev08, ev0c, ev0e, ev12, ev16, ev1a, ev1c, ev20] =
              [ev08] ++ [ev0c] ++ [ev0e] ++ [ev12] ++ [ev16] ++ [ev1a] ++ [ev1c] ++ [ev20] := rfl
          rw [hsplit]
          simp only [dataBytes_append, hdb_nil_08, hdb_c1.1, hdb_nil_0e, hdb_l3.1, hdb_nil_16,
            hdb_nil_1a, hdb_nil_1c, hdb_nil_20, List.nil_append, List.append_nil]
          simp [loopRawReads, hwd, List.filter_append]
        · have hsplit : [ev08, ev0c, ev0e, ev12, ev16, ev1a, ev1c, ev20] =
              [ev08] ++ [ev0c] ++ [ev0e] ++ [ev12] ++ [ev16] ++ [ev1a] ++ [ev1c] ++ [ev20] := rfl
          rw [hsplit]
          simp only [dataBytes_append, hdb_nil_08, hdb_c1.2, hdb_nil_0e, hdb_l3.2, hdb_nil_16,
            hdb_nil_1a, hdb_nil_1c, hdb_nil_20, List.append_nil]
        · simp [loopSteps, hwd]
        · intro ev hev
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
          rcases hev with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
            simp [ev08, ev0c, ev0e, ev12, ev16, ev1a, ev1c, ev20,
              hsp_s, hs1_sp, hs2_sp, hs3_sp, hs4_sp, hs5_sp, hs6_sp, hs7_sp]
        · intro ev hev
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
          rcases hev with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
      · have hlt : (s6.reg 14#5).toNat < (s6.reg 7#5).toNat := hlt_iff.mpr hr0
        have hs7_def : s7 = { s6 with pc := s6.pc + 0xffffffffffffffec#64 } := by
          dsimp only [s7]; rw [cpuStep_1c, ite_eq_left hlt]
        have hs7_mem : s7.mem = e.cpu.mem := by rw [hs7_def]; exact hs6_mem
        have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 0x08 := by
          rw [hs7_def, hs6_pc, BitVec.add_assoc]; first | rfl | (congr 1; decide)
        have hprev' : ∀ j < k + 1, u64At m (a.data1 + 8 * j) = u64At m (a.data2 + 8 * j) := by
          intro j hj
          by_cases hjk : j < k
          · exact hprev j hjk
          · have hjeq : j = k := by omega
            subst hjeq; exact hwd
        obtain ⟨m_mid, s_mid, evs_rest, seg_rest, hb_mid, hag_mid, hmem_mid, hpc_mid,
          hr10_mid, hr11_mid, hr12_mid, hr13_mid, hpres_mid, hreads_rest, hwrites_rest,
          hlen_rest, hsp_rest, htgt_rest⟩ :=
          ih (k + 1) (by omega) (by omega) hprev' m7 s7 hb7 hag7 hs7_mem hs7_pc
            (by rw [hs7_def, cpuSetPC_reg]; exact hs6_r10) (by rw [hs7_def, cpuSetPC_reg]; exact hs6_r11)
            (by rw [hs7_def, cpuSetPC_reg]; exact hs6_r12) (by rw [hs7_def, cpuSetPC_reg]; exact hs6_r13)
            (by rw [hs7_def, cpuSetPC_reg]; exact hs6_r14) (by rw [hs7_def, cpuSetPC_reg]; exact hs6_r7) hs7_pres
        let seg7 : Seg e.canRead m_in s m7 s7 [ev08, ev0c, ev0e, ev12, ev16, ev1a, ev1c] :=
          seg5.append (Seg.step rfl hm6 rfl hag6 (Seg.step rfl hm7 rfl hag7 Seg.nil))
        refine ⟨m_mid, s_mid, [ev08, ev0c, ev0e, ev12, ev16, ev1a, ev1c] ++ evs_rest,
          seg7.append seg_rest, hb_mid, hag_mid, hmem_mid, hpc_mid, hr10_mid, hr11_mid,
          hr12_mid, hr13_mid, hpres_mid, ?_, ?_, ?_, ?_, ?_⟩
        · rw [dataBytes_append]
          have hsplit : [ev08, ev0c, ev0e, ev12, ev16, ev1a, ev1c] =
              [ev08] ++ [ev0c] ++ [ev0e] ++ [ev12] ++ [ev16] ++ [ev1a] ++ [ev1c] := rfl
          rw [hsplit]
          simp only [dataBytes_append, hdb_nil_08, hdb_c1.1, hdb_nil_0e, hdb_l3.1, hdb_nil_16,
            hdb_nil_1a, hdb_nil_1c, List.nil_append, List.append_nil, hreads_rest]
          simp [loopRawReads, hwd, List.filter_append, List.append_assoc]
        · rw [dataBytes_append]
          have hsplit : [ev08, ev0c, ev0e, ev12, ev16, ev1a, ev1c] =
              [ev08] ++ [ev0c] ++ [ev0e] ++ [ev12] ++ [ev16] ++ [ev1a] ++ [ev1c] := rfl
          rw [hsplit]
          simp only [dataBytes_append, hdb_nil_08, hdb_c1.2, hdb_nil_0e, hdb_l3.2, hdb_nil_16,
            hdb_nil_1a, hdb_nil_1c, List.append_nil, hwrites_rest]
        · rw [List.length_append, hlen_rest]
          simp [loopSteps, hwd, hr0]
        · intro ev hev
          rcases List.mem_append.mp hev with h1 | h2
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
            rcases h1 with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
              simp [ev08, ev0c, ev0e, ev12, ev16, ev1a, ev1c,
                hsp_s, hs1_sp, hs2_sp, hs3_sp, hs4_sp, hs5_sp, hs6_sp]
          · exact hsp_rest ev h2
        · intro ev hev
          rcases List.mem_append.mp hev with h1 | h2
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
            rcases h1 with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
          · exact htgt_rest ev h2
    · have hrs_ne : s4.reg 15#5 ≠ s4.reg 16#5 := mt heq_iff.mp hwd
      have hweq : wordsEqual m a.data1 a.data2 = false :=
        wordsEqual_eq_false_of_ne m a.data1 a.data2 k hk16 hwd
      have hs5_def : s5 = { s4 with pc := s4.pc + 12#64 } := by
        dsimp only [s5]; rw [cpuStep_16, ite_eq_left hrs_ne]
      have hs5_mem : s5.mem = e.cpu.mem := by rw [hs5_def]; exact hs4_mem
      have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 0x22 := by
        rw [hs5_def, hs4_pc]; rw [BitVec.add_assoc]; first | rfl | (congr 1; decide)
      refine ⟨m5, s5, [ev08, ev0c, ev0e, ev12, ev16], seg5, hb5, hag5, hs5_mem,
        by rw [hweq]; simp [hs5_pc],
        by rw [hs5_def, cpuSetPC_reg]; exact hs4_r10, by rw [hs5_def, cpuSetPC_reg]; exact hs4_r11,
        by rw [hs5_def, cpuSetPC_reg]; exact hs4_r12, by rw [hs5_def, cpuSetPC_reg]; exact hs4_r13,
        hs5_pres, ?_, ?_, ?_, ?_, ?_⟩
      · have hsplit : [ev08, ev0c, ev0e, ev12, ev16] =
            [ev08] ++ [ev0c] ++ [ev0e] ++ [ev12] ++ [ev16] := rfl
        rw [hsplit]
        simp only [dataBytes_append, hdb_nil_08, hdb_c1.1, hdb_nil_0e, hdb_l3.1, hdb_nil_16,
          List.nil_append, List.append_nil]
        simp [loopRawReads, hwd, List.filter_append]
      · have hsplit : [ev08, ev0c, ev0e, ev12, ev16] =
            [ev08] ++ [ev0c] ++ [ev0e] ++ [ev12] ++ [ev16] := rfl
        rw [hsplit]
        simp only [dataBytes_append, hdb_nil_08, hdb_c1.2, hdb_nil_0e, hdb_l3.2, hdb_nil_16,
          List.append_nil]
      · simp [loopSteps, hwd]
      · intro ev hev
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with rfl|rfl|rfl|rfl|rfl <;>
          simp [ev08, ev0c, ev0e, ev12, ev16, hsp_s, hs1_sp, hs2_sp, hs3_sp, hs4_sp]
      · intro ev hev
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with rfl|rfl|rfl|rfl|rfl <;> rfl

/-! ## Tail3 evaluation (`0x30` .. `0x40`) -/

private theorem eval_tail3 (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hfit1 : Fits a.data1 128) (hfit2 : Fits a.data2 128)
    (hal1 : a.data1 % 8 = 0) (hal2 : a.data2 % 8 = 0)
    (hwin : RAMWindow e.base fetchTextBytes) (hba : e.base.toNat % 4 = 0)
    (himg : ∀ i < bytes0.size, e.cpu.mem (e.base + BitVec.ofNat 64 i) = linkedByte i)
    (himgRead : ∀ q, Within e.base.toNat fetchTextBytes q → e.canRead q 1 = true)
    (hrw : ∀ q, e.canRead q 1 = true → RAMWindow q 1)
    (hreadPerm : ∀ q, spec.readable m a q → e.canRead q 1 = true)
    (hm : ∀ p, e.cpu.mem p = m p)
    (m_in : SailMachine) (s : CPU) (hb : ScalarBoard m_in) (hag : StateAgrees e.canRead m_in s)
    (hsmem : s.mem = e.cpu.mem) (hpc : s.pc = e.base + BitVec.ofNat 64 0x30)
    (hr10 : s.reg 10#5 = addr a.data1) (hr11 : s.reg 11#5 = addr a.data2)
    (hr12 : s.reg 12#5 = addr a.out) (hr13 : s.reg 13#5 = 0#64)
    (hpres : ∀ p ∈ trackedRegs, s.reg (BitVec.ofNat 5 p) = e.cpu.reg (BitVec.ofNat 5 p)) :
    ∃ m_mid s_mid evs,
      Seg e.canRead m_in s m_mid s_mid evs ∧
      ScalarBoard m_mid ∧ StateAgrees e.canRead m_mid s_mid ∧
      s_mid.mem = e.cpu.mem ∧
      s_mid.pc = e.base + BitVec.ofNat 64 0x44 ∧
      s_mid.reg 12#5 = addr a.out ∧
      s_mid.reg 13#5 = (if u64At m (a.data1 + 0x30) < u64At m (a.data2 + 0x30) ∧
          u64At m (a.data2 + 0x58) < u64At m (a.data1 + 0x58) then 1#64 else 0#64) ∧
      (∀ p ∈ trackedRegs, s_mid.reg (BitVec.ofNat 5 p) = e.cpu.reg (BitVec.ofNat 5 p)) ∧
      dataBytes e false evs = (tail3RawReads m a).filter (pubFilter e) ∧
      dataBytes e true evs = [] ∧
      evs.length = tail3Steps m a ∧
      (∀ ev ∈ evs, ev.sp = e.cpu.reg 2) ∧
      (∀ ev ∈ evs, ev.target = none) := by
  have himg_s : ∀ i < bytes0.size, s.mem (e.base + BitVec.ofNat 64 i) = linkedByte i := by
    simpa [hsmem] using himg
  have hsp_s : s.reg 2#5 = e.cpu.reg 2 := hpres 2 (List.mem_cons_of_mem 1 (by simp [lp64dPreservedRegs]))
  have hfit1_30 : Fits (a.data1 + 0x30) 8 := by unfold Fits at hfit1 ⊢; omega
  have hfit2_30 : Fits (a.data2 + 0x30) 8 := by unfold Fits at hfit2 ⊢; omega
  have hfit1_58 : Fits (a.data1 + 0x58) 8 := by unfold Fits at hfit1 ⊢; omega
  have hfit2_58 : Fits (a.data2 + 0x58) 8 := by unfold Fits at hfit2 ⊢; omega
  have hal1_30 : (a.data1 + 0x30) % 8 = 0 := by omega
  have hal2_30 : (a.data2 + 0x30) % 8 = 0 := by omega
  have hal1_58 : (a.data1 + 0x58) % 8 = 0 := by omega
  have hal2_58 : (a.data2 + 0x58) % 8 = 0 := by omega
  have had1_30 : addr a.data1 + 48#64 = addr (a.data1 + 0x30) :=
    addr_add_nat a.data1 0x30 (by unfold Fits at hfit1; omega)
  have had2_30 : addr a.data2 + 48#64 = addr (a.data2 + 0x30) :=
    addr_add_nat a.data2 0x30 (by unfold Fits at hfit2; omega)
  have had1_58 : addr a.data1 + 88#64 = addr (a.data1 + 0x58) :=
    addr_add_nat a.data1 0x58 (by unfold Fits at hfit1; omega)
  have had2_58 : addr a.data2 + 88#64 = addr (a.data2 + 0x58) :=
    addr_add_nat a.data2 0x58 (by unfold Fits at hfit2; omega)
  -- 0x30: c.ld a5, 0x30(a0)
  obtain ⟨m1, hm1, hb1, hag1⟩ := step_c_ld m_in s e.base 0x30 (by decide) (by decide)
    0x791c#16 lh_30 rvc_30 6#5 2#3 7#3 10#5 15#5 48#12 rfl rfl (by decide) i30 rfl (dec_30 m_in hb)
    (a.data1 + 0x30) hfit1_30 hal1_30 (by simpa [hr10] using had1_30)
    hag hb hwin hba himg_s himgRead hrw hpc
    (perm_data_field (Or.inl rfl) hfit1 hreadPerm 0x30 (by decide))
  let s1 := cpuStep s i30
  have hs1_def : s1 = cpuPut (cpuAdvance s 2) 15#5 (read64Mem e.cpu.mem (addr (a.data1 + 0x30))) := by
    dsimp only [s1]; rw [cpuStep_30, hr10, had1_30, hsmem]
  have hs1_mem : s1.mem = e.cpu.mem := by rw [hs1_def]; exact hsmem
  have himg1 : ∀ i < bytes0.size, s1.mem (e.base + BitVec.ofNat 64 i) = linkedByte i := by
    simpa [hs1_mem] using himg
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 0x32 := by
    rw [hs1_def, cpuPut_pc, cpuAdvance_pc, hpc]; rw [BitVec.add_assoc]; first | rfl | (congr 1; decide)
  have hs1_r10 : s1.reg 10#5 = addr a.data1 := by rw [hs1_def, cpuPut_reg_ne _ (by decide) (by decide)]; exact hr10
  have hs1_r11 : s1.reg 11#5 = addr a.data2 := by rw [hs1_def, cpuPut_reg_ne _ (by decide) (by decide)]; exact hr11
  have hs1_r12 : s1.reg 12#5 = addr a.out := by rw [hs1_def, cpuPut_reg_ne _ (by decide) (by decide)]; exact hr12
  have hs1_r13 : s1.reg 13#5 = 0#64 := by rw [hs1_def, cpuPut_reg_ne _ (by decide) (by decide)]; exact hr13
  have hs1_r15 : s1.reg 15#5 = read64Mem e.cpu.mem (addr (a.data1 + 0x30)) := by rw [hs1_def, cpuPut_reg_eq _ (by decide)]
  have hs1_sp : s1.reg 2#5 = e.cpu.reg 2 := by rw [hs1_def, cpuPut_reg_ne _ (by decide) (by decide)]; exact hsp_s
  have hag1' : StateAgrees e.canRead m1 s1 := by
    have hr : cpuStep s i30 = cpuPut (cpuAdvance s 2) 15#5 (read64Mem s.mem (addr (a.data1 + 0x30))) := by
      rw [cpuStep_30, hr10, had1_30]
    rw [show s1 = cpuStep s i30 from rfl, hr]; exact hag1
  -- 0x32: ld a6, 0x30(a1)
  obtain ⟨m2, hm2, hb2, hag2⟩ := step_load64 m1 s1 e.base 0x32 (by decide) (by decide)
    0x0305b803#32 lw_32 not_rvc_32 48#12 11#5 16#5 i32 rfl (dec_32 m1 hb1)
    (a.data2 + 0x30) hfit2_30 hal2_30 (by simpa [hs1_r11] using had2_30)
    hag1' hb1 hwin hba himg1 himgRead hrw hs1_pc
    (perm_data_field (Or.inr rfl) hfit2 hreadPerm 0x30 (by decide))
  let s2 := cpuStep s1 i32
  have hs2_def : s2 = cpuPut (cpuAdvance s1 4) 16#5 (read64Mem e.cpu.mem (addr (a.data2 + 0x30))) := by
    dsimp only [s2]; rw [cpuStep_32, hs1_r11, had2_30, hs1_mem]
  have hs2_mem : s2.mem = e.cpu.mem := by rw [hs2_def]; exact hs1_mem
  have himg2 : ∀ i < bytes0.size, s2.mem (e.base + BitVec.ofNat 64 i) = linkedByte i := by
    simpa [hs2_mem] using himg
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 0x36 := by
    rw [hs2_def, cpuPut_pc, cpuAdvance_pc, hs1_pc]; rw [BitVec.add_assoc]; first | rfl | (congr 1; decide)
  have hs2_r10 : s2.reg 10#5 = addr a.data1 := by rw [hs2_def, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs1_r10
  have hs2_r11 : s2.reg 11#5 = addr a.data2 := by rw [hs2_def, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs1_r11
  have hs2_r12 : s2.reg 12#5 = addr a.out := by rw [hs2_def, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs1_r12
  have hs2_r13 : s2.reg 13#5 = 0#64 := by rw [hs2_def, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs1_r13
  have hs2_r15 : s2.reg 15#5 = read64Mem e.cpu.mem (addr (a.data1 + 0x30)) := by
    rw [hs2_def, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs1_r15
  have hs2_r16 : s2.reg 16#5 = read64Mem e.cpu.mem (addr (a.data2 + 0x30)) := by
    rw [hs2_def, cpuPut_reg_eq _ (by decide)]
  have hs2_sp : s2.reg 2#5 = e.cpu.reg 2 := by rw [hs2_def, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs1_sp
  have hag2' : StateAgrees e.canRead m2 s2 := by
    have hr : cpuStep s1 i32 = cpuPut (cpuAdvance s1 4) 16#5 (read64Mem s1.mem (addr (a.data2 + 0x30))) := by
      rw [cpuStep_32, hs1_r11, had2_30]
    rw [show s2 = cpuStep s1 i32 from rfl, hr]; exact hag2
  -- 0x36: bgeu a5, a6, 0x44
  obtain ⟨m3, hm3, hb3, hag3⟩ := step_36 m2 s2 e.base hag2' hb2 hwin hba himg2 himgRead hs2_pc
  let s3 := cpuStep s2 i36
  have hs3_sp : s3.reg 2#5 = e.cpu.reg 2 := by
    change (cpuStep s2 i36).reg 2#5 = e.cpu.reg 2
    rw [cpuStep_36]; split <;> exact hs2_sp
  have hs3_pres : ∀ p ∈ trackedRegs, s3.reg (BitVec.ofNat 5 p) = e.cpu.reg (BitVec.ofNat 5 p) := by
    intro p hp
    have h2p : s2.reg (BitVec.ofNat 5 p) = e.cpu.reg (BitVec.ofNat 5 p) := by
      rw [hs2_def, cpuPut_reg_ne _ (tracked_ne_0 hp) (tracked_ne_16 hp), cpuAdvance_reg,
        hs1_def, cpuPut_reg_ne _ (tracked_ne_0 hp) (tracked_ne_15 hp), cpuAdvance_reg]
      exact hpres p hp
    change (cpuStep s2 i36).reg (BitVec.ofNat 5 p) = e.cpu.reg (BitVec.ofNat 5 p)
    rw [cpuStep_36]; split <;> exact h2p
  have hr15_nat : (s2.reg 15#5).toNat = u64At m (a.data1 + 0x30) := by
    rw [hs2_r15, show e.cpu.mem = m from funext hm]; exact read64Mem_eq_u64At m (a.data1 + 0x30) hfit1_30
  have hr16_nat : (s2.reg 16#5).toNat = u64At m (a.data2 + 0x30) := by
    rw [hs2_r16, show e.cpu.mem = m from funext hm]; exact read64Mem_eq_u64At m (a.data2 + 0x30) hfit2_30
  let ev30 : Event := ⟨s.pc, s.reg 2#5, dataAccessesAt s i30, none⟩
  let ev32 : Event := ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 i32, none⟩
  let ev36 : Event := ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 i36, none⟩
  have hdb_30 : dataBytes e false [ev30] = (rawRead8 (a.data1 + 0x30)).filter (pubFilter e) ∧
      dataBytes e true [ev30] = [] :=
    dataBytes_read8_step e s i30 (a.data1 + 0x30) (by simp [dataAccessesAt, hr10, had1_30])
  have hdb_32 : dataBytes e false [ev32] = (rawRead8 (a.data2 + 0x30)).filter (pubFilter e) ∧
      dataBytes e true [ev32] = [] :=
    dataBytes_read8_step e s1 i32 (a.data2 + 0x30) (by simp [dataAccessesAt, hs1_r11, had2_30])
  have hdb_nil_36 : ∀ w, dataBytes e w [ev36] = [] := fun w =>
    dataBytes_eq_nil_of_all e w _ (by simp [ev36, dataAccessesAt])
  let seg3 : Seg e.canRead m_in s m3 s3 [ev30, ev32, ev36] :=
    Seg.step rfl hm1 rfl hag1' (Seg.step rfl hm2 rfl hag2' (Seg.step rfl hm3 rfl hag3 Seg.nil))
  by_cases hlt : u64At m (a.data1 + 0x30) < u64At m (a.data2 + 0x30)
  · have hnotle : ¬((s2.reg 16#5).toNat ≤ (s2.reg 15#5).toNat) := by
      rw [hr15_nat, hr16_nat]; omega
    have hs3_def : s3 = cpuAdvance s2 4 := by dsimp only [s3]; rw [cpuStep_36, ite_eq_right hnotle]
    have hs3_mem : s3.mem = e.cpu.mem := by rw [hs3_def]; exact hs2_mem
    have himg3 : ∀ i < bytes0.size, s3.mem (e.base + BitVec.ofNat 64 i) = linkedByte i := by
      simpa [hs3_mem] using himg
    have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 0x3a := by
      rw [hs3_def, cpuAdvance_pc, hs2_pc]; rw [BitVec.add_assoc]; first | rfl | (congr 1; decide)
    have hs3_r10 : s3.reg 10#5 = addr a.data1 := by rw [hs3_def]; exact hs2_r10
    have hs3_r11 : s3.reg 11#5 = addr a.data2 := by rw [hs3_def]; exact hs2_r11
    have hs3_r12 : s3.reg 12#5 = addr a.out := by rw [hs3_def]; exact hs2_r12
    -- 0x3a: c.ld a5, 0x58(a1)
    obtain ⟨m4, hm4, hb4, hag4⟩ := step_c_ld m3 s3 e.base 0x3a (by decide) (by decide)
      0x6dbc#16 lh_3a rvc_3a 11#5 3#3 7#3 11#5 15#5 88#12 rfl rfl (by decide) i3a rfl (dec_3a m3 hb3)
      (a.data2 + 0x58) hfit2_58 hal2_58 (by simpa [hs3_r11] using had2_58)
      hag3 hb3 hwin hba himg3 himgRead hrw hs3_pc
      (perm_data_field (Or.inr rfl) hfit2 hreadPerm 0x58 (by decide))
    let s4 := cpuStep s3 i3a
    have hs4_def : s4 = cpuPut (cpuAdvance s3 2) 15#5 (read64Mem e.cpu.mem (addr (a.data2 + 0x58))) := by
      dsimp only [s4]; rw [cpuStep_3a, hs3_r11, had2_58, hs3_mem]
    have hs4_mem : s4.mem = e.cpu.mem := by rw [hs4_def]; exact hs3_mem
    have himg4 : ∀ i < bytes0.size, s4.mem (e.base + BitVec.ofNat 64 i) = linkedByte i := by
      simpa [hs4_mem] using himg
    have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 0x3c := by
      rw [hs4_def, cpuPut_pc, cpuAdvance_pc, hs3_pc]; rw [BitVec.add_assoc]; first | rfl | (congr 1; decide)
    have hs4_r10 : s4.reg 10#5 = addr a.data1 := by rw [hs4_def, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs3_r10
    have hs4_r12 : s4.reg 12#5 = addr a.out := by rw [hs4_def, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs3_r12
    have hs4_r15 : s4.reg 15#5 = read64Mem e.cpu.mem (addr (a.data2 + 0x58)) := by
      rw [hs4_def, cpuPut_reg_eq _ (by decide)]
    have hs4_sp : s4.reg 2#5 = e.cpu.reg 2 := by rw [hs4_def, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs3_sp
    have hag4' : StateAgrees e.canRead m4 s4 := by
      have hr : cpuStep s3 i3a = cpuPut (cpuAdvance s3 2) 15#5 (read64Mem s3.mem (addr (a.data2 + 0x58))) := by
        rw [cpuStep_3a, hs3_r11, had2_58]
      rw [show s4 = cpuStep s3 i3a from rfl, hr]; exact hag4
    -- 0x3c: ld a6, 0x58(a0)
    obtain ⟨m5, hm5, hb5, hag5⟩ := step_load64 m4 s4 e.base 0x3c (by decide) (by decide)
      0x05853803#32 lw_3c not_rvc_3c 88#12 10#5 16#5 i3c rfl (dec_3c m4 hb4)
      (a.data1 + 0x58) hfit1_58 hal1_58 (by simpa [hs4_r10] using had1_58)
      hag4' hb4 hwin hba himg4 himgRead hrw hs4_pc
      (perm_data_field (Or.inl rfl) hfit1 hreadPerm 0x58 (by decide))
    let s5 := cpuStep s4 i3c
    have hs5_def : s5 = cpuPut (cpuAdvance s4 4) 16#5 (read64Mem e.cpu.mem (addr (a.data1 + 0x58))) := by
      dsimp only [s5]; rw [cpuStep_3c, hs4_r10, had1_58, hs4_mem]
    have hs5_mem : s5.mem = e.cpu.mem := by rw [hs5_def]; exact hs4_mem
    have himg5 : ∀ i < bytes0.size, s5.mem (e.base + BitVec.ofNat 64 i) = linkedByte i := by
      simpa [hs5_mem] using himg
    have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 0x40 := by
      rw [hs5_def, cpuPut_pc, cpuAdvance_pc, hs4_pc]; rw [BitVec.add_assoc]; first | rfl | (congr 1; decide)
    have hs5_r12 : s5.reg 12#5 = addr a.out := by rw [hs5_def, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs4_r12
    have hs5_r15 : s5.reg 15#5 = read64Mem e.cpu.mem (addr (a.data2 + 0x58)) := by
      rw [hs5_def, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs4_r15
    have hs5_r16 : s5.reg 16#5 = read64Mem e.cpu.mem (addr (a.data1 + 0x58)) := by
      rw [hs5_def, cpuPut_reg_eq _ (by decide)]
    have hs5_sp : s5.reg 2#5 = e.cpu.reg 2 := by rw [hs5_def, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs4_sp
    have hag5' : StateAgrees e.canRead m5 s5 := by
      have hr : cpuStep s4 i3c = cpuPut (cpuAdvance s4 4) 16#5 (read64Mem s4.mem (addr (a.data1 + 0x58))) := by
        rw [cpuStep_3c, hs4_r10, had1_58]
      rw [show s5 = cpuStep s4 i3c from rfl, hr]; exact hag5
    -- 0x40: sltu a3, a5, a6
    let vres : Addr := if u64At m (a.data2 + 0x58) < u64At m (a.data1 + 0x58) then 1#64 else 0#64
    have h5_r15_nat : (s5.reg 15#5).toNat = u64At m (a.data2 + 0x58) := by
      rw [hs5_r15, show e.cpu.mem = m from funext hm]; exact read64Mem_eq_u64At m (a.data2 + 0x58) hfit2_58
    have h5_r16_nat : (s5.reg 16#5).toNat = u64At m (a.data1 + 0x58) := by
      rw [hs5_r16, show e.cpu.mem = m from funext hm]; exact read64Mem_eq_u64At m (a.data1 + 0x58) hfit1_58
    obtain ⟨m6, hm6, hb6, hag6⟩ := step_rtype m5 s5 e.base 0x40 (by decide) (by decide)
      0x0107b6b3#32 lw_40 not_rvc_40 16#5 15#5 13#5 .SLTU i40 rfl (dec_40 m5 hb5)
      vres (by simp [h5_r15_nat, h5_r16_nat, vres])
      hag5' hb5 hwin hba himg5 himgRead hs5_pc
    let s6 := cpuStep s5 i40
    have hs6_def : s6 = cpuPut (cpuAdvance s5 4) 13#5 vres := by
      dsimp only [s6]; rw [cpuStep_40, h5_r15_nat, h5_r16_nat]
    have hs6_mem : s6.mem = e.cpu.mem := by rw [hs6_def]; exact hs5_mem
    have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 0x44 := by
      rw [hs6_def, cpuPut_pc, cpuAdvance_pc, hs5_pc]; rw [BitVec.add_assoc]; first | rfl | (congr 1; decide)
    have hs6_r12 : s6.reg 12#5 = addr a.out := by rw [hs6_def, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs5_r12
    have hs6_r13 : s6.reg 13#5 = vres := by rw [hs6_def, cpuPut_reg_eq _ (by decide)]
    have hs6_pres : ∀ p ∈ trackedRegs, s6.reg (BitVec.ofNat 5 p) = e.cpu.reg (BitVec.ofNat 5 p) := by
      intro p hp
      rw [hs6_def, cpuPut_reg_ne _ (tracked_ne_0 hp) (tracked_ne_13 hp), cpuAdvance_reg,
        hs5_def, cpuPut_reg_ne _ (tracked_ne_0 hp) (tracked_ne_16 hp), cpuAdvance_reg,
        hs4_def, cpuPut_reg_ne _ (tracked_ne_0 hp) (tracked_ne_15 hp), cpuAdvance_reg]
      exact hs3_pres p hp
    have hag6' : StateAgrees e.canRead m6 s6 := by
      have hr : cpuStep s5 i40 = cpuPut (cpuAdvance s5 4) 13#5 vres := by
        rw [cpuStep_40, h5_r15_nat, h5_r16_nat]
      rw [show s6 = cpuStep s5 i40 from rfl, hr]; exact hag6
    let ev3a : Event := ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 i3a, none⟩
    let ev3c : Event := ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 i3c, none⟩
    let ev40 : Event := ⟨s5.pc, s5.reg 2#5, dataAccessesAt s5 i40, none⟩
    have hdb_3a : dataBytes e false [ev3a] = (rawRead8 (a.data2 + 0x58)).filter (pubFilter e) ∧
        dataBytes e true [ev3a] = [] :=
      dataBytes_read8_step e s3 i3a (a.data2 + 0x58) (by simp [dataAccessesAt, hs3_r11, had2_58])
    have hdb_3c : dataBytes e false [ev3c] = (rawRead8 (a.data1 + 0x58)).filter (pubFilter e) ∧
        dataBytes e true [ev3c] = [] :=
      dataBytes_read8_step e s4 i3c (a.data1 + 0x58) (by simp [dataAccessesAt, hs4_r10, had1_58])
    have hdb_nil_40 : ∀ w, dataBytes e w [ev40] = [] := fun w =>
      dataBytes_eq_nil_of_all e w _ (by simp [ev40, dataAccessesAt])
    let seg6 : Seg e.canRead m_in s m6 s6 [ev30, ev32, ev36, ev3a, ev3c, ev40] :=
      seg3.append (Seg.step rfl hm4 rfl hag4' (Seg.step rfl hm5 rfl hag5' (Seg.step rfl hm6 rfl hag6' Seg.nil)))
    refine ⟨m6, s6, [ev30, ev32, ev36, ev3a, ev3c, ev40], seg6, hb6, hag6', hs6_mem, hs6_pc,
      hs6_r12, by rw [hs6_r13]; simp [vres, hlt], hs6_pres, ?_, ?_, ?_, ?_, ?_⟩
    · have hsplit : [ev30, ev32, ev36, ev3a, ev3c, ev40] =
          [ev30] ++ [ev32] ++ [ev36] ++ [ev3a] ++ [ev3c] ++ [ev40] := rfl
      rw [hsplit]
      simp only [dataBytes_append, hdb_30.1, hdb_32.1, hdb_nil_36, hdb_3a.1, hdb_3c.1, hdb_nil_40,
        List.append_nil]
      simp [tail3RawReads, hlt, List.filter_append, List.append_assoc]
    · have hsplit : [ev30, ev32, ev36, ev3a, ev3c, ev40] =
          [ev30] ++ [ev32] ++ [ev36] ++ [ev3a] ++ [ev3c] ++ [ev40] := rfl
      rw [hsplit]
      simp only [dataBytes_append, hdb_30.2, hdb_32.2, hdb_nil_36, hdb_3a.2, hdb_3c.2, hdb_nil_40,
        List.append_nil]
    · simp [tail3Steps, hlt]
    · intro ev hev
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp [ev30, ev32, ev36, ev3a, ev3c, ev40, hsp_s, hs1_sp, hs2_sp, hs3_sp, hs4_sp, hs5_sp]
    · intro ev hev
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  · have hle : (s2.reg 16#5).toNat ≤ (s2.reg 15#5).toNat := by
      rw [hr15_nat, hr16_nat]; omega
    have hs3_def : s3 = { s2 with pc := s2.pc + 14#64 } := by dsimp only [s3]; rw [cpuStep_36, ite_eq_left hle]
    have hs3_mem : s3.mem = e.cpu.mem := by rw [hs3_def]; exact hs2_mem
    have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 0x44 := by
      rw [hs3_def, hs2_pc]; rw [BitVec.add_assoc]; first | rfl | (congr 1; decide)
    have hs3_r12 : s3.reg 12#5 = addr a.out := by rw [hs3_def]; exact hs2_r12
    have hs3_r13 : s3.reg 13#5 = 0#64 := by rw [hs3_def]; exact hs2_r13
    refine ⟨m3, s3, [ev30, ev32, ev36], seg3, hb3, hag3, hs3_mem, hs3_pc,
      hs3_r12, by rw [hs3_r13]; simp [hlt], hs3_pres, ?_, ?_, ?_, ?_, ?_⟩
    · have hsplit : [ev30, ev32, ev36] = [ev30] ++ [ev32] ++ [ev36] := rfl
      rw [hsplit]
      simp only [dataBytes_append, hdb_30.1, hdb_32.1, hdb_nil_36, List.append_nil]
      simp [tail3RawReads, hlt, List.filter_append]
    · have hsplit : [ev30, ev32, ev36] = [ev30] ++ [ev32] ++ [ev36] := rfl
      rw [hsplit]
      simp only [dataBytes_append, hdb_30.2, hdb_32.2, hdb_nil_36, List.append_nil]
    · simp [tail3Steps, hlt]
    · intro ev hev
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl|rfl|rfl <;> simp [ev30, ev32, ev36, hsp_s, hs1_sp, hs2_sp]
    · intro ev hev
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl|rfl|rfl <;> rfl

/-! ## Post-loop evaluation (`0x22`..`0x2e` or `0x30`..`0x40`) -/

private theorem eval_post (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hfit1 : Fits a.data1 128) (hfit2 : Fits a.data2 128)
    (hal1 : a.data1 % 8 = 0) (hal2 : a.data2 % 8 = 0)
    (hwin : RAMWindow e.base fetchTextBytes) (hba : e.base.toNat % 4 = 0)
    (himg : ∀ i < bytes0.size, e.cpu.mem (e.base + BitVec.ofNat 64 i) = linkedByte i)
    (himgRead : ∀ q, Within e.base.toNat fetchTextBytes q → e.canRead q 1 = true)
    (hrw : ∀ q, e.canRead q 1 = true → RAMWindow q 1)
    (hreadPerm : ∀ q, spec.readable m a q → e.canRead q 1 = true)
    (hm : ∀ p, e.cpu.mem p = m p)
    (m_in : SailMachine) (s : CPU) (hb : ScalarBoard m_in) (hag : StateAgrees e.canRead m_in s)
    (hsmem : s.mem = e.cpu.mem)
    (hpc : s.pc = e.base + BitVec.ofNat 64 (if wordsEqual m a.data1 a.data2 then 0x30 else 0x22))
    (hr10 : s.reg 10#5 = addr a.data1) (hr11 : s.reg 11#5 = addr a.data2)
    (hr12 : s.reg 12#5 = addr a.out) (hr13 : s.reg 13#5 = 0#64)
    (hpres : ∀ p ∈ trackedRegs, s.reg (BitVec.ofNat 5 p) = e.cpu.reg (BitVec.ofNat 5 p)) :
    ∃ m_mid s_mid evs,
      Seg e.canRead m_in s m_mid s_mid evs ∧
      ScalarBoard m_mid ∧ StateAgrees e.canRead m_mid s_mid ∧
      s_mid.mem = e.cpu.mem ∧
      s_mid.pc = e.base + BitVec.ofNat 64 0x44 ∧
      s_mid.reg 12#5 = addr a.out ∧
      s_mid.reg 13#5 = (if ref m a then 1#64 else 0#64) ∧
      (∀ p ∈ trackedRegs, s_mid.reg (BitVec.ofNat 5 p) = e.cpu.reg (BitVec.ofNat 5 p)) ∧
      dataBytes e false evs = (postRawReads m a).filter (pubFilter e) ∧
      dataBytes e true evs = [] ∧
      evs.length = postSteps m a ∧
      (∀ ev ∈ evs, ev.sp = e.cpu.reg 2) ∧
      (∀ ev ∈ evs, ev.target = none) := by
  by_cases hw : wordsEqual m a.data1 a.data2 = true
  · have hpc30 : s.pc = e.base + BitVec.ofNat 64 0x30 := by simpa [hw] using hpc
    obtain ⟨m_mid, s_mid, evs, seg, hb', hag', hmem', hpc', hr12', hr13', hpres', hr, hwr, hlen, hsp, htgt⟩ :=
      eval_tail3 e m a hfit1 hfit2 hal1 hal2 hwin hba himg himgRead hrw hreadPerm hm
        m_in s hb hag hsmem hpc30 hr10 hr11 hr12 hr13 hpres
    have href_eq : ref m a = (decide (u64At m (a.data1 + 0x30) < u64At m (a.data2 + 0x30)) &&
        decide (u64At m (a.data2 + 0x58) < u64At m (a.data1 + 0x58))) := by
      rw [ref_eq, hw]; rfl
    refine ⟨m_mid, s_mid, evs, seg, hb', hag', hmem', hpc', hr12', ?_, hpres', ?_, hwr, ?_, hsp, htgt⟩
    · rw [hr13', href_eq]; simp
    · simpa [postRawReads, hw] using hr
    · simpa [postSteps, hw] using hlen
  · have hwf : wordsEqual m a.data1 a.data2 = false := Bool.eq_false_iff.mpr hw
    have hpc22 : s.pc = e.base + BitVec.ofNat 64 0x22 := by simpa [hwf] using hpc
    have himg_s : ∀ i < bytes0.size, s.mem (e.base + BitVec.ofNat 64 i) = linkedByte i := by
      simpa [hsmem] using himg
    have hsp_s : s.reg 2#5 = e.cpu.reg 2 := hpres 2 (List.mem_cons_of_mem 1 (by simp [lp64dPreservedRegs]))
    have hfit1_58 : Fits (a.data1 + 0x58) 8 := by unfold Fits at hfit1 ⊢; omega
    have hfit2_58 : Fits (a.data2 + 0x58) 8 := by unfold Fits at hfit2 ⊢; omega
    have hal1_58 : (a.data1 + 0x58) % 8 = 0 := by omega
    have hal2_58 : (a.data2 + 0x58) % 8 = 0 := by omega
    have had1_58 : addr a.data1 + 88#64 = addr (a.data1 + 0x58) :=
      addr_add_nat a.data1 0x58 (by unfold Fits at hfit1; omega)
    have had2_58 : addr a.data2 + 88#64 = addr (a.data2 + 0x58) :=
      addr_add_nat a.data2 0x58 (by unfold Fits at hfit2; omega)
    -- 0x22: c.ld a5, 0x58(a0)
    obtain ⟨m1, hm1, hb1, hag1⟩ := step_c_ld m_in s e.base 0x22 (by decide) (by decide)
      0x6d3c#16 lh_22 rvc_22 11#5 2#3 7#3 10#5 15#5 88#12 rfl rfl (by decide) i22 rfl (dec_22 m_in hb)
      (a.data1 + 0x58) hfit1_58 hal1_58 (by simpa [hr10] using had1_58)
      hag hb hwin hba himg_s himgRead hrw hpc22
      (perm_data_field (Or.inl rfl) hfit1 hreadPerm 0x58 (by decide))
    let s1 := cpuStep s i22
    have hs1_def : s1 = cpuPut (cpuAdvance s 2) 15#5 (read64Mem e.cpu.mem (addr (a.data1 + 0x58))) := by
      dsimp only [s1]; rw [cpuStep_22, hr10, had1_58, hsmem]
    have hs1_mem : s1.mem = e.cpu.mem := by rw [hs1_def]; exact hsmem
    have himg1 : ∀ i < bytes0.size, s1.mem (e.base + BitVec.ofNat 64 i) = linkedByte i := by
      simpa [hs1_mem] using himg
    have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 0x24 := by
      rw [hs1_def, cpuPut_pc, cpuAdvance_pc, hpc22]; rw [BitVec.add_assoc]; first | rfl | (congr 1; decide)
    have hs1_r10 : s1.reg 10#5 = addr a.data1 := by rw [hs1_def, cpuPut_reg_ne _ (by decide) (by decide)]; exact hr10
    have hs1_r11 : s1.reg 11#5 = addr a.data2 := by rw [hs1_def, cpuPut_reg_ne _ (by decide) (by decide)]; exact hr11
    have hs1_r12 : s1.reg 12#5 = addr a.out := by rw [hs1_def, cpuPut_reg_ne _ (by decide) (by decide)]; exact hr12
    have hs1_r13 : s1.reg 13#5 = 0#64 := by rw [hs1_def, cpuPut_reg_ne _ (by decide) (by decide)]; exact hr13
    have hs1_r15 : s1.reg 15#5 = read64Mem e.cpu.mem (addr (a.data1 + 0x58)) := by rw [hs1_def, cpuPut_reg_eq _ (by decide)]
    have hs1_sp : s1.reg 2#5 = e.cpu.reg 2 := by rw [hs1_def, cpuPut_reg_ne _ (by decide) (by decide)]; exact hsp_s
    have hag1' : StateAgrees e.canRead m1 s1 := by
      have hr : cpuStep s i22 = cpuPut (cpuAdvance s 2) 15#5 (read64Mem s.mem (addr (a.data1 + 0x58))) := by
        rw [cpuStep_22, hr10, had1_58]
      rw [show s1 = cpuStep s i22 from rfl, hr]; exact hag1
    -- 0x24: ld a6, 0x58(a1)
    obtain ⟨m2, hm2, hb2, hag2⟩ := step_load64 m1 s1 e.base 0x24 (by decide) (by decide)
      0x0585b803#32 lw_24 not_rvc_24 88#12 11#5 16#5 i24 rfl (dec_24 m1 hb1)
      (a.data2 + 0x58) hfit2_58 hal2_58 (by simpa [hs1_r11] using had2_58)
      hag1' hb1 hwin hba himg1 himgRead hrw hs1_pc
      (perm_data_field (Or.inr rfl) hfit2 hreadPerm 0x58 (by decide))
    let s2 := cpuStep s1 i24
    have hs2_def : s2 = cpuPut (cpuAdvance s1 4) 16#5 (read64Mem e.cpu.mem (addr (a.data2 + 0x58))) := by
      dsimp only [s2]; rw [cpuStep_24, hs1_r11, had2_58, hs1_mem]
    have hs2_mem : s2.mem = e.cpu.mem := by rw [hs2_def]; exact hs1_mem
    have himg2 : ∀ i < bytes0.size, s2.mem (e.base + BitVec.ofNat 64 i) = linkedByte i := by
      simpa [hs2_mem] using himg
    have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 0x28 := by
      rw [hs2_def, cpuPut_pc, cpuAdvance_pc, hs1_pc]; rw [BitVec.add_assoc]; first | rfl | (congr 1; decide)
    have hs2_r10 : s2.reg 10#5 = addr a.data1 := by rw [hs2_def, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs1_r10
    have hs2_r11 : s2.reg 11#5 = addr a.data2 := by rw [hs2_def, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs1_r11
    have hs2_r12 : s2.reg 12#5 = addr a.out := by rw [hs2_def, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs1_r12
    have hs2_r13 : s2.reg 13#5 = 0#64 := by rw [hs2_def, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs1_r13
    have hs2_r15 : s2.reg 15#5 = read64Mem e.cpu.mem (addr (a.data1 + 0x58)) := by
      rw [hs2_def, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs1_r15
    have hs2_r16 : s2.reg 16#5 = read64Mem e.cpu.mem (addr (a.data2 + 0x58)) := by
      rw [hs2_def, cpuPut_reg_eq _ (by decide)]
    have hs2_sp : s2.reg 2#5 = e.cpu.reg 2 := by rw [hs2_def, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs1_sp
    have hag2' : StateAgrees e.canRead m2 s2 := by
      have hr : cpuStep s1 i24 = cpuPut (cpuAdvance s1 4) 16#5 (read64Mem s1.mem (addr (a.data2 + 0x58))) := by
        rw [cpuStep_24, hs1_r11, had2_58]
      rw [show s2 = cpuStep s1 i24 from rfl, hr]; exact hag2
    -- 0x28: bne a5, a6, 0x30
    obtain ⟨m3, hm3, hb3, hag3⟩ := step_28 m2 s2 e.base hag2' hb2 hwin hba himg2 himgRead hs2_pc
    let s3 := cpuStep s2 i28
    have hs3_sp : s3.reg 2#5 = e.cpu.reg 2 := by
      change (cpuStep s2 i28).reg 2#5 = e.cpu.reg 2
      rw [cpuStep_28]; split <;> exact hs2_sp
    have hs3_pres : ∀ p ∈ trackedRegs, s3.reg (BitVec.ofNat 5 p) = e.cpu.reg (BitVec.ofNat 5 p) := by
      intro p hp
      have h2p : s2.reg (BitVec.ofNat 5 p) = e.cpu.reg (BitVec.ofNat 5 p) := by
        rw [hs2_def, cpuPut_reg_ne _ (tracked_ne_0 hp) (tracked_ne_16 hp), cpuAdvance_reg,
          hs1_def, cpuPut_reg_ne _ (tracked_ne_0 hp) (tracked_ne_15 hp), cpuAdvance_reg]
        exact hpres p hp
      change (cpuStep s2 i28).reg (BitVec.ofNat 5 p) = e.cpu.reg (BitVec.ofNat 5 p)
      rw [cpuStep_28]; split <;> exact h2p
    have heq_iff : (s2.reg 15#5 = s2.reg 16#5) ↔ (u64At m (a.data1 + 0x58) = u64At m (a.data2 + 0x58)) := by
      have hd := read64Mem_eq_iff_u64At e.cpu.mem m hm hfit1_58 hfit2_58
      rw [hs2_r15, hs2_r16]
      simpa [decide_eq_true_eq] using Bool.eq_iff_iff.mp hd
    let ev22 : Event := ⟨s.pc, s.reg 2#5, dataAccessesAt s i22, none⟩
    let ev24 : Event := ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 i24, none⟩
    let ev28 : Event := ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 i28, none⟩
    have hdb_22 : dataBytes e false [ev22] = (rawRead8 (a.data1 + 0x58)).filter (pubFilter e) ∧
        dataBytes e true [ev22] = [] :=
      dataBytes_read8_step e s i22 (a.data1 + 0x58) (by simp [dataAccessesAt, hr10, had1_58])
    have hdb_24 : dataBytes e false [ev24] = (rawRead8 (a.data2 + 0x58)).filter (pubFilter e) ∧
        dataBytes e true [ev24] = [] :=
      dataBytes_read8_step e s1 i24 (a.data2 + 0x58) (by simp [dataAccessesAt, hs1_r11, had2_58])
    have hdb_nil_28 : ∀ w, dataBytes e w [ev28] = [] := fun w =>
      dataBytes_eq_nil_of_all e w _ (by simp [ev28, dataAccessesAt])
    let seg3 : Seg e.canRead m_in s m3 s3 [ev22, ev24, ev28] :=
      Seg.step rfl hm1 rfl hag1' (Seg.step rfl hm2 rfl hag2' (Seg.step rfl hm3 rfl hag3 Seg.nil))
    by_cases hteq : u64At m (a.data1 + 0x58) = u64At m (a.data2 + 0x58)
    · have hrs_eq : s2.reg 15#5 = s2.reg 16#5 := heq_iff.mpr hteq
      have hs3_def : s3 = cpuAdvance s2 4 := by dsimp only [s3]; rw [cpuStep_28, ite_eq_right (fun h => h hrs_eq)]
      have hs3_mem : s3.mem = e.cpu.mem := by rw [hs3_def]; exact hs2_mem
      have himg3 : ∀ i < bytes0.size, s3.mem (e.base + BitVec.ofNat 64 i) = linkedByte i := by
        simpa [hs3_mem] using himg
      have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 0x2c := by
        rw [hs3_def, cpuAdvance_pc, hs2_pc]; rw [BitVec.add_assoc]; first | rfl | (congr 1; decide)
      have hs3_r12 : s3.reg 12#5 = addr a.out := by rw [hs3_def]; exact hs2_r12
      -- 0x2c: c.li a3, 1
      obtain ⟨m4, hm4, hb4, hag4⟩ := step_c_li m3 s3 e.base 0x2c (by decide) (by decide)
        0x4685#16 lh_2c rvc_2c 1#6 13#5 1#64 (by decide) (by decide) (dec_2c m3 hb3)
        hag3 hb3 hwin hba himg3 himgRead hs3_pc
      let s4 := cpuStep s3 i2c
      have hs4_def : s4 = cpuPut (cpuAdvance s3 2) 13#5 1#64 := cpuStep_2c s3
      have hs4_mem : s4.mem = e.cpu.mem := by rw [hs4_def]; exact hs3_mem
      have himg4 : ∀ i < bytes0.size, s4.mem (e.base + BitVec.ofNat 64 i) = linkedByte i := by
        simpa [hs4_mem] using himg
      have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 0x2e := by
        rw [hs4_def, cpuPut_pc, cpuAdvance_pc, hs3_pc]; rw [BitVec.add_assoc]; first | rfl | (congr 1; decide)
      have hs4_r12 : s4.reg 12#5 = addr a.out := by rw [hs4_def, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs3_r12
      have hs4_r13 : s4.reg 13#5 = 1#64 := by rw [hs4_def, cpuPut_reg_eq _ (by decide)]
      have hs4_sp : s4.reg 2#5 = e.cpu.reg 2 := by rw [hs4_def, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs3_sp
      have hs4_pres : ∀ p ∈ trackedRegs, s4.reg (BitVec.ofNat 5 p) = e.cpu.reg (BitVec.ofNat 5 p) := by
        intro p hp
        rw [hs4_def, cpuPut_reg_ne _ (tracked_ne_0 hp) (tracked_ne_13 hp)]
        exact hs3_pres p hp
      -- 0x2e: c.j 0x44
      obtain ⟨m5, hm5, hb5, hag5⟩ := step_c_j m4 s4 e.base 0x2e (by decide) (by decide)
        0xa819#16 lh_2e rvc_2e 11#11 22#21 22#64 (by decide) (by decide) (by decide) (dec_2e m4 hb4)
        hag4 hb4 hwin hba himg4 himgRead hs4_pc
      let s5 := cpuStep s4 i2e
      have hs5_def : s5 = { s4 with pc := s4.pc + 22#64 } := cpuStep_2e s4
      have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 0x44 := by
        rw [hs5_def, hs4_pc]; rw [BitVec.add_assoc]; first | rfl | (congr 1; decide)
      have href_true : ref m a = true := by
        rw [ref_eq, hwf]
        change (true && decide (u64At m (a.data1 + 0x58) = u64At m (a.data2 + 0x58)) || _) = true
        rw [decide_eq_true hteq]; rfl
      let ev2c : Event := ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 i2c, none⟩
      let ev2e : Event := ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 i2e, none⟩
      have hdb_nil_2c : ∀ w, dataBytes e w [ev2c] = [] := fun w =>
        dataBytes_eq_nil_of_all e w _ (by simp [ev2c, dataAccessesAt])
      have hdb_nil_2e : ∀ w, dataBytes e w [ev2e] = [] := fun w =>
        dataBytes_eq_nil_of_all e w _ (by simp [ev2e, dataAccessesAt])
      let seg5 : Seg e.canRead m_in s m5 s5 [ev22, ev24, ev28, ev2c, ev2e] :=
        seg3.append (Seg.step rfl hm4 rfl hag4 (Seg.step rfl hm5 rfl hag5 Seg.nil))
      refine ⟨m5, s5, [ev22, ev24, ev28, ev2c, ev2e], seg5, hb5, hag5, hs4_mem, hs5_pc,
        by rw [hs5_def]; exact hs4_r12,
        by rw [hs5_def]; change s4.reg 13#5 = _; rw [hs4_r13, href_true]; rfl,
        fun p hp => by rw [hs5_def]; exact hs4_pres p hp, ?_, ?_, ?_, ?_, ?_⟩
      · have hsplit : [ev22, ev24, ev28, ev2c, ev2e] =
            [ev22] ++ [ev24] ++ [ev28] ++ [ev2c] ++ [ev2e] := rfl
        rw [hsplit]
        simp only [dataBytes_append, hdb_22.1, hdb_24.1, hdb_nil_28, hdb_nil_2c, hdb_nil_2e, List.append_nil]
        simp [postRawReads, hwf, hteq, List.filter_append]
      · have hsplit : [ev22, ev24, ev28, ev2c, ev2e] =
            [ev22] ++ [ev24] ++ [ev28] ++ [ev2c] ++ [ev2e] := rfl
        rw [hsplit]
        simp only [dataBytes_append, hdb_22.2, hdb_24.2, hdb_nil_28, hdb_nil_2c, hdb_nil_2e, List.append_nil]
      · simp [postSteps, hwf, hteq]
      · intro ev hev
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with rfl|rfl|rfl|rfl|rfl <;>
          simp [ev22, ev24, ev28, ev2c, ev2e, hsp_s, hs1_sp, hs2_sp, hs3_sp, hs4_sp]
      · intro ev hev
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with rfl|rfl|rfl|rfl|rfl <;> rfl
    · have hrs_ne : s2.reg 15#5 ≠ s2.reg 16#5 := mt heq_iff.mp hteq
      have hs3_def : s3 = { s2 with pc := s2.pc + 8#64 } := by dsimp only [s3]; rw [cpuStep_28, ite_eq_left hrs_ne]
      have hs3_mem : s3.mem = e.cpu.mem := by rw [hs3_def]; exact hs2_mem
      have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 0x30 := by
        rw [hs3_def, hs2_pc]; rw [BitVec.add_assoc]; first | rfl | (congr 1; decide)
      obtain ⟨m_mid, s_mid, evs_tail, seg_tail, hb', hag', hmem', hpc', hr12', hr13', hpres',
        hreads_tail, hwrites_tail, hlen_tail, hsp_tail, htgt_tail⟩ :=
        eval_tail3 e m a hfit1 hfit2 hal1 hal2 hwin hba himg himgRead hrw hreadPerm hm
          m3 s3 hb3 hag3 hs3_mem hs3_pc
          (by rw [hs3_def]; exact hs2_r10) (by rw [hs3_def]; exact hs2_r11)
          (by rw [hs3_def]; exact hs2_r12) (by rw [hs3_def]; exact hs2_r13) hs3_pres
      have href_eq : ref m a = (decide (u64At m (a.data1 + 0x30) < u64At m (a.data2 + 0x30)) &&
          decide (u64At m (a.data2 + 0x58) < u64At m (a.data1 + 0x58))) := by
        rw [ref_eq, hwf]
        change (true && decide (u64At m (a.data1 + 0x58) = u64At m (a.data2 + 0x58)) ||
          (decide (u64At m (a.data1 + 0x30) < u64At m (a.data2 + 0x30)) &&
           decide (u64At m (a.data2 + 0x58) < u64At m (a.data1 + 0x58)))) = _
        rw [decide_eq_false hteq]; rfl
      refine ⟨m_mid, s_mid, [ev22, ev24, ev28] ++ evs_tail, seg3.append seg_tail, hb', hag',
        hmem', hpc', hr12', ?_, hpres', ?_, ?_, ?_, ?_, ?_⟩
      · rw [hr13', href_eq]; simp
      · rw [dataBytes_append]
        have hsplit : [ev22, ev24, ev28] = [ev22] ++ [ev24] ++ [ev28] := rfl
        rw [hsplit]
        simp only [dataBytes_append, hdb_22.1, hdb_24.1, hdb_nil_28, List.append_nil, hreads_tail]
        simp [postRawReads, hwf, hteq, List.filter_append, List.append_assoc]
      · rw [dataBytes_append]
        have hsplit : [ev22, ev24, ev28] = [ev22] ++ [ev24] ++ [ev28] := rfl
        rw [hsplit]
        simp only [dataBytes_append, hdb_22.2, hdb_24.2, hdb_nil_28, List.append_nil, hwrites_tail]
      · rw [List.length_append, hlen_tail]
        simp [postSteps, hwf, hteq]
      · intro ev hev
        rcases List.mem_append.mp hev with h1 | h2
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
          rcases h1 with rfl|rfl|rfl <;> simp [ev22, ev24, ev28, hsp_s, hs1_sp, hs2_sp]
        · exact hsp_tail ev h2
      · intro ev hev
        rcases List.mem_append.mp hev with h1 | h2
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
          rcases h1 with rfl|rfl|rfl <;> rfl
        · exact htgt_tail ev h2

/-! ## Epilogue evaluation (`0x44` .. `0x48`) -/

private theorem eval_epilogue (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hfit_out : Fits a.out 8) (hal_out : a.out % 8 = 0)
    (htext : e.textBytes = fetchTextBytes) (hwin : RAMWindow e.base fetchTextBytes) (hba : e.base.toNat % 4 = 0)
    (himg : ∀ i < bytes0.size, e.cpu.mem (e.base + BitVec.ofNat 64 i) = linkedByte i)
    (himgRead : ∀ q, Within e.base.toNat fetchTextBytes q → e.canRead q 1 = true)
    (hrw : ∀ q, e.canRead q 1 = true → RAMWindow q 1)
    (hwritePerm : ∀ q, spec.writable m a q → e.canRead q 1 = true ∧ e.canWrite q 1 = true)
    (hdataApart : ∀ q, spec.writable m a q → ¬image e q)
    (hm : ∀ p, e.cpu.mem p = m p)
    (hra2 : (e.cpu.reg 1#5).toNat % 2 = 0)
    (m_in : SailMachine) (s : CPU) (hb : ScalarBoard m_in) (hag : StateAgrees e.canRead m_in s)
    (hsmem : s.mem = e.cpu.mem) (hpc : s.pc = e.base + BitVec.ofNat 64 0x44)
    (hr12 : s.reg 12#5 = addr a.out) (v : BitVec 64) (hr13 : s.reg 13#5 = v)
    (hpres : ∀ p ∈ trackedRegs, s.reg (BitVec.ofNat 5 p) = e.cpu.reg (BitVec.ofNat 5 p)) :
    ∃ f : Final, ∃ evs,
      SailWalk e.canRead m_in s f.sail f.cpu evs ∧
      f.cpu.pc = e.cpu.reg 1 ∧
      (∀ r ∈ lp64dPreservedRegs, f.cpu.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      f.cpu.reg 10 = 0#64 ∧
      (∀ p, f.cpu.mem p = store64Mem m (addr a.out) v p) ∧
      dataBytes e false evs = [] ∧
      dataBytes e true evs = (rawRead8 a.out).filter (pubFilter e) ∧
      evs.length = 3 ∧
      (∀ ev ∈ evs, ev.sp = e.cpu.reg 2) ∧
      (∀ ev ∈ evs, ev.target = none) := by
  have himg_s : ∀ i < bytes0.size, s.mem (e.base + BitVec.ofNat 64 i) = linkedByte i := by
    simpa [hsmem] using himg
  have hsp_s : s.reg 2#5 = e.cpu.reg 2 := hpres 2 (List.mem_cons_of_mem 1 (by simp [lp64dPreservedRegs]))
  have hra_s : s.reg 1#5 = e.cpu.reg 1 := hpres 1 (List.mem_cons_self ..)
  have hra2_s : (s.reg 1#5).toNat % 2 = 0 := by rw [hra_s]; exact hra2
  have had_lt : (addr a.out).toNat + 8 ≤ 2 ^ 64 := by
    unfold Fits at hfit_out
    rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hfit_out
  have hwin_out : RAMWindow (s.reg 12#5) 8 := by
    rw [hr12]
    refine ramWindow8_of had_lt hrw fun j hj => ?_
    exact (hwritePerm _ (rawRead8_mem_within hfit_out (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩))).1
  have hlt_out : a.out < 2 ^ 64 := by unfold Fits at hfit_out; omega
  have hal_s12 : (s.reg 12#5).toNat % 8 = 0 := by
    rw [hr12, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_out]; exact hal_out
  -- 0x44: c.sd a3, 0(a2)
  obtain ⟨m1, hm1, hb1, hag1⟩ := step_44 m_in s e.base hag hb hwin hba himg_s himgRead hpc hwin_out hal_s12
  let s1 := cpuStep s i44
  have hs1_def : s1 = { cpuAdvance s 2 with mem := store64Mem e.cpu.mem (addr a.out) v } := by
    dsimp only [s1]; rw [cpuStep_44, hsmem, hr12, hr13]
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 0x46 := by
    rw [hs1_def, cpuAdvance_pc, hpc]; rw [BitVec.add_assoc]; first | rfl | (congr 1; decide)
  have hs1_sp : s1.reg 2#5 = e.cpu.reg 2 := by rw [hs1_def]; exact hsp_s
  have hs1_ra : s1.reg 1#5 = e.cpu.reg 1 := by rw [hs1_def]; exact hra_s
  have hs1_pres : ∀ p ∈ trackedRegs, s1.reg (BitVec.ofNat 5 p) = e.cpu.reg (BitVec.ofNat 5 p) := by
    intro p hp; rw [hs1_def]; exact hpres p hp
  have himg1 : ∀ i < bytes0.size, s1.mem (e.base + BitVec.ofNat 64 i) = linkedByte i := by
    intro i hi
    have hp_img : image e (e.base + BitVec.ofNat 64 i) := by
      unfold image Within
      rw [htext]
      have hsz : bytes0.size = 74 := bytes0_size
      have hfsz : fetchTextBytes = 76 := rfl
      have hno := hwin.noWrap
      have hi76 : i < 76 := Nat.lt_of_lt_of_le (hsz ▸ hi) (by omega)
      have hnat : (e.base + BitVec.ofNat 64 i).toNat = e.base.toNat + i := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)]
      rw [hnat, hfsz]; exact ⟨by omega, by omega⟩
    have hnw : ¬Within a.out 8 (e.base + BitVec.ofNat 64 i) :=
      fun hw => hdataApart _ hw hp_img
    rw [hs1_def]
    change store64Mem e.cpu.mem (addr a.out) v (e.base + BitVec.ofNat 64 i) = linkedByte i
    rw [store64Mem_outside e.cpu.mem a.out v hfit_out _ hnw]
    exact himg i hi
  -- 0x46: c.li a0, 0
  obtain ⟨m2, hm2, hb2, hag2⟩ := step_c_li m1 s1 e.base 0x46 (by decide) (by decide)
    0x4501#16 lh_46 rvc_46 0#6 10#5 0#64 (by decide) (by decide) (dec_46 m1 hb1)
    hag1 hb1 hwin hba himg1 himgRead hs1_pc
  let s2 := cpuStep s1 i46
  have hs2_def : s2 = cpuPut (cpuAdvance s1 2) 10#5 0#64 := cpuStep_46 s1
  have hs2_mem : s2.mem = s1.mem := by rw [hs2_def]; rfl
  have himg2 : ∀ i < bytes0.size, s2.mem (e.base + BitVec.ofNat 64 i) = linkedByte i := by
    simpa [hs2_mem] using himg1
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 0x48 := by
    rw [hs2_def, cpuPut_pc, cpuAdvance_pc, hs1_pc]; rw [BitVec.add_assoc]; first | rfl | (congr 1; decide)
  have hs2_r10 : s2.reg 10#5 = 0#64 := by rw [hs2_def, cpuPut_reg_eq _ (by decide)]
  have hs2_sp : s2.reg 2#5 = e.cpu.reg 2 := by rw [hs2_def, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs1_sp
  have hs2_ra : s2.reg 1#5 = e.cpu.reg 1 := by rw [hs2_def, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs1_ra
  have hs2_pres : ∀ p ∈ trackedRegs, s2.reg (BitVec.ofNat 5 p) = e.cpu.reg (BitVec.ofNat 5 p) := by
    intro p hp
    rw [hs2_def, cpuPut_reg_ne _ (tracked_ne_0 hp) (tracked_ne_10 hp)]
    exact hs1_pres p hp
  -- 0x48: c.jr ra
  obtain ⟨m3, hm3, hb3, hag3⟩ := step_48 m2 s2 e.base hag2 hb2 hwin hba himg2 himgRead hs2_pc
    (by rw [hs2_ra]; exact hra2)
  let s3 := cpuStep s2 i48
  have hs3_def : s3 = { s2 with pc := s2.reg 1#5 } := cpuStep_48 s2
  let ev44 : Event := ⟨s.pc, s.reg 2#5, dataAccessesAt s i44, none⟩
  let ev46 : Event := ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 i46, none⟩
  let ev48 : Event := ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 i48, none⟩
  have hwalk : SailWalk e.canRead m_in s m3 s3 [ev44, ev46, ev48] :=
    GenericSailWalk.step rfl hm1 rfl hag1
      (GenericSailWalk.step rfl hm2 rfl hag2
        (GenericSailWalk.last rfl hm3 rfl hag3))
  have hdb_w : dataBytes e false [ev44] = [] ∧
      dataBytes e true [ev44] = (rawRead8 a.out).filter (pubFilter e) := by
    constructor
    · exact dataBytes_eq_nil_of_all e false _ (by simp [ev44, dataAccessesAt])
    · simp [ev44, dataBytes, dataAccessesAt, hr12, DataAccess.addresses, rawRead8]; rfl
  have hdb_nil_46 : ∀ w, dataBytes e w [ev46] = [] := fun w =>
    dataBytes_eq_nil_of_all e w _ (by simp [ev46, dataAccessesAt])
  have hdb_nil_48 : ∀ w, dataBytes e w [ev48] = [] := fun w =>
    dataBytes_eq_nil_of_all e w _ (by simp [ev48, dataAccessesAt])
  refine ⟨⟨m3, s3⟩, [ev44, ev46, ev48], hwalk,
    by rw [hs3_def, hs2_ra],
    fun p hp => by rw [hs3_def]; exact hs2_pres p (List.mem_cons_of_mem 1 hp),
    by rw [hs3_def]; exact hs2_r10,
    fun p => by
      change s3.mem p = store64Mem m (addr a.out) v p
      rw [hs3_def, hs2_mem, hs1_def]
      change store64Mem e.cpu.mem (addr a.out) v p = store64Mem m (addr a.out) v p
      rw [show e.cpu.mem = m from funext hm],
    ?_, ?_, rfl, ?_, ?_⟩
  · have hsplit : [ev44, ev46, ev48] = [ev44] ++ [ev46] ++ [ev48] := rfl
    rw [hsplit]
    simp only [dataBytes_append, hdb_w.1, hdb_nil_46, hdb_nil_48, List.append_nil]
  · have hsplit : [ev44, ev46, ev48] = [ev44] ++ [ev46] ++ [ev48] := rfl
    rw [hsplit]
    simp only [dataBytes_append, hdb_w.2, hdb_nil_46, hdb_nil_48, List.append_nil]
  · intro ev hev
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl|rfl|rfl <;> simp [ev44, ev46, ev48, hsp_s, hs1_sp, hs2_sp]
  · intro ev hev
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl|rfl|rfl <;> rfl

/-! ## Full Function Evaluation (`0x00` .. `0x48`) -/

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hadm : machine.admissible e m a) :
    ∃ f : Final, ∃ evs,
      e.execRun e.sail e.cpu f.sail f.cpu evs ∧
      f.cpu.pc = e.cpu.reg 1 ∧
      (∀ r ∈ lp64dPreservedRegs, f.cpu.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      f.cpu.reg 10 = 0#64 ∧
      (∀ p, f.cpu.mem p = store64Mem m (addr a.out) (if ref m a then 1#64 else 0#64) p) ∧
      dataBytes e false evs = (expectedRawReads m a).filter (pubFilter e) ∧
      dataBytes e true evs = (rawRead8 a.out).filter (pubFilter e) ∧
      (∀ ev ∈ evs, ev.target = none) ∧
      (∀ ev ∈ evs, ev.sp = e.cpu.reg 2) ∧
      evs.length = expectedSteps m a := by
  obtain ⟨hfix, hAd⟩ := hadm
  obtain ⟨htext, hentry, hview, hboard, hplaced, himgRead, hexec⟩ := hfix
  obtain ⟨hb0, hrw⟩ := hboard ▸ hAd.board
  obtain ⟨hwin0, hba, himg⟩ := hplaced ▸ hAd.placed
  have hwin : RAMWindow e.base fetchTextBytes := htext ▸ hwin0
  have himgRead' : ∀ q, Within e.base.toNat fetchTextBytes q → e.canRead q 1 = true :=
    himgRead ▸ hAd.imageRead
  have hag0 : StateAgrees e.canRead e.sail e.cpu := hview ▸ hAd.view
  have hpc0 : e.cpu.pc = e.base + BitVec.ofNat 64 0 := by
    rw [hAd.pc, hentry]
  have hal1 : a.data1 % 8 = 0 := hent.1
  have hal2 : a.data2 % 8 = 0 := hent.2.1
  have hal_out : a.out % 8 = 0 := hent.2.2.1
  have hfit1 : Fits a.data1 128 := hent.2.2.2.1
  have hfit2 : Fits a.data2 128 := hent.2.2.2.2.1
  have hfit_out : Fits a.out 8 := hent.2.2.2.2.2.1
  have hr10_0 : e.cpu.reg 10#5 = addr a.data1 := by
    have h := hAd.argRegs 0 (by simp [argsList, Lantern.Reference.IsSlashableAttestationData.argsList])
    simpa [argsList, Lantern.Reference.IsSlashableAttestationData.argsList, addr, Lantern.Reference.addr] using h
  have hr11_0 : e.cpu.reg 11#5 = addr a.data2 := by
    have h := hAd.argRegs 1 (by simp [argsList, Lantern.Reference.IsSlashableAttestationData.argsList])
    simpa [argsList, Lantern.Reference.IsSlashableAttestationData.argsList, addr, Lantern.Reference.addr] using h
  have hr12_0 : e.cpu.reg 12#5 = addr a.out := by
    have h := hAd.argRegs 2 (by simp [argsList, Lantern.Reference.IsSlashableAttestationData.argsList])
    simpa [argsList, Lantern.Reference.IsSlashableAttestationData.argsList, addr, Lantern.Reference.addr] using h
  -- 0x00: c.li a3, 0
  obtain ⟨m1, hm1, hb1, hag1⟩ := step_c_li e.sail e.cpu e.base 0x00 (by decide) (by decide)
    0x4681#16 lh_00 rvc_00 0#6 13#5 0#64 (by decide) (by decide) (dec_00 e.sail hb0)
    hag0 hb0 hwin hba himg himgRead' hpc0
  let s1 := cpuStep e.cpu i00
  have hs1_def : s1 = cpuPut (cpuAdvance e.cpu 2) 13#5 0#64 := cpuStep_00 e.cpu
  have hs1_mem : s1.mem = e.cpu.mem := by rw [hs1_def]; rfl
  have himg1 : ∀ i < bytes0.size, s1.mem (e.base + BitVec.ofNat 64 i) = linkedByte i := by
    simpa [hs1_mem] using himg
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 0x02 := by
    rw [hs1_def, cpuPut_pc, cpuAdvance_pc, hpc0]; rw [BitVec.add_assoc]; first | rfl | (congr 1; decide)
  have hs1_r10 : s1.reg 10#5 = addr a.data1 := by rw [hs1_def, cpuPut_reg_ne _ (by decide) (by decide)]; exact hr10_0
  have hs1_r11 : s1.reg 11#5 = addr a.data2 := by rw [hs1_def, cpuPut_reg_ne _ (by decide) (by decide)]; exact hr11_0
  have hs1_r12 : s1.reg 12#5 = addr a.out := by rw [hs1_def, cpuPut_reg_ne _ (by decide) (by decide)]; exact hr12_0
  have hs1_r13 : s1.reg 13#5 = 0#64 := by rw [hs1_def, cpuPut_reg_eq _ (by decide)]
  have hs1_sp : s1.reg 2#5 = e.cpu.reg 2 := by rw [hs1_def, cpuPut_reg_ne _ (by decide) (by decide)]; rfl
  have hs1_pres : ∀ p ∈ trackedRegs, s1.reg (BitVec.ofNat 5 p) = e.cpu.reg (BitVec.ofNat 5 p) := by
    intro p hp; rw [hs1_def, cpuPut_reg_ne _ (tracked_ne_0 hp) (tracked_ne_13 hp), cpuAdvance_reg]
  -- 0x02: c.li a4, 0
  obtain ⟨m2, hm2, hb2, hag2⟩ := step_c_li m1 s1 e.base 0x02 (by decide) (by decide)
    0x4701#16 lh_02 rvc_02 0#6 14#5 0#64 (by decide) (by decide) (dec_02 m1 hb1)
    hag1 hb1 hwin hba himg1 himgRead' hs1_pc
  let s2 := cpuStep s1 i02
  have hs2_def : s2 = cpuPut (cpuAdvance s1 2) 14#5 0#64 := cpuStep_02 s1
  have hs2_mem : s2.mem = e.cpu.mem := by rw [hs2_def]; exact hs1_mem
  have himg2 : ∀ i < bytes0.size, s2.mem (e.base + BitVec.ofNat 64 i) = linkedByte i := by
    simpa [hs2_mem] using himg
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 0x04 := by
    rw [hs2_def, cpuPut_pc, cpuAdvance_pc, hs1_pc]; rw [BitVec.add_assoc]; first | rfl | (congr 1; decide)
  have hs2_r10 : s2.reg 10#5 = addr a.data1 := by rw [hs2_def, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs1_r10
  have hs2_r11 : s2.reg 11#5 = addr a.data2 := by rw [hs2_def, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs1_r11
  have hs2_r12 : s2.reg 12#5 = addr a.out := by rw [hs2_def, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs1_r12
  have hs2_r13 : s2.reg 13#5 = 0#64 := by rw [hs2_def, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs1_r13
  have hs2_r14 : s2.reg 14#5 = 0#64 := by rw [hs2_def, cpuPut_reg_eq _ (by decide)]
  have hs2_sp : s2.reg 2#5 = e.cpu.reg 2 := by rw [hs2_def, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs1_sp
  have hs2_pres : ∀ p ∈ trackedRegs, s2.reg (BitVec.ofNat 5 p) = e.cpu.reg (BitVec.ofNat 5 p) := by
    intro p hp; rw [hs2_def, cpuPut_reg_ne _ (tracked_ne_0 hp) (tracked_ne_14 hp), cpuAdvance_reg]; exact hs1_pres p hp
  -- 0x04: addi t2, zero, 0x80
  obtain ⟨m3, hm3, hb3, hag3⟩ := step_04 m2 s2 e.base hag2 hb2 hwin hba himg2 himgRead' hs2_pc
  let s3 := cpuStep s2 i04
  have hs3_def : s3 = cpuPut (cpuAdvance s2 4) 7#5 0x80#64 := cpuStep_04 s2
  have hs3_mem : s3.mem = e.cpu.mem := by rw [hs3_def]; exact hs2_mem
  have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 0x08 := by
    rw [hs3_def, cpuPut_pc, cpuAdvance_pc, hs2_pc]; rw [BitVec.add_assoc]; first | rfl | (congr 1; decide)
  have hs3_r10 : s3.reg 10#5 = addr a.data1 := by rw [hs3_def, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs2_r10
  have hs3_r11 : s3.reg 11#5 = addr a.data2 := by rw [hs3_def, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs2_r11
  have hs3_r12 : s3.reg 12#5 = addr a.out := by rw [hs3_def, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs2_r12
  have hs3_r13 : s3.reg 13#5 = 0#64 := by rw [hs3_def, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs2_r13
  have hs3_r14 : s3.reg 14#5 = BitVec.ofNat 64 (8 * 0) := by
    rw [hs3_def, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs2_r14
  have hs3_r7 : s3.reg 7#5 = 0x80#64 := by rw [hs3_def, cpuPut_reg_eq _ (by decide)]
  have hs3_sp : s3.reg 2#5 = e.cpu.reg 2 := by rw [hs3_def, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs2_sp
  have hs3_pres : ∀ p ∈ trackedRegs, s3.reg (BitVec.ofNat 5 p) = e.cpu.reg (BitVec.ofNat 5 p) := by
    intro p hp; rw [hs3_def, cpuPut_reg_ne _ (tracked_ne_0 hp) (tracked_ne_7 hp), cpuAdvance_reg]; exact hs2_pres p hp
  let ev00 : Event := ⟨e.cpu.pc, e.cpu.reg 2#5, dataAccessesAt e.cpu i00, none⟩
  let ev02 : Event := ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 i02, none⟩
  let ev04 : Event := ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 i04, none⟩
  have hdb_nil_00 : ∀ w, dataBytes e w [ev00] = [] := fun w =>
    dataBytes_eq_nil_of_all e w _ (by simp [ev00, dataAccessesAt])
  have hdb_nil_02 : ∀ w, dataBytes e w [ev02] = [] := fun w =>
    dataBytes_eq_nil_of_all e w _ (by simp [ev02, dataAccessesAt])
  have hdb_nil_04 : ∀ w, dataBytes e w [ev04] = [] := fun w =>
    dataBytes_eq_nil_of_all e w _ (by simp [ev04, dataAccessesAt])
  let seg_pre : Seg e.canRead e.sail e.cpu m3 s3 [ev00, ev02, ev04] :=
    Seg.step rfl hm1 rfl hag1 (Seg.step rfl hm2 rfl hag2 (Seg.step rfl hm3 rfl hag3 Seg.nil))
  -- Loop 0x08..0x20
  obtain ⟨m_lp, s_lp, evs_lp, seg_lp, hb_lp, hag_lp, hmem_lp, hpc_lp, hr10_lp, hr11_lp,
    hr12_lp, hr13_lp, hpres_lp, hr_lp, hw_lp, hlen_lp, hsp_lp, htgt_lp⟩ :=
    eval_loop e m a hfit1 hfit2 hal1 hal2 hwin hba himg himgRead' hrw hAd.readPerm hAd.memory
      16 0 (by decide) (by decide) (fun j hj => by omega)
      m3 s3 hb3 hag3 hs3_mem hs3_pc hs3_r10 hs3_r11 hs3_r12 hs3_r13 hs3_r14 hs3_r7 hs3_pres
  -- Post 0x22..0x40
  obtain ⟨m_post, s_post, evs_post, seg_post, hb_post, hag_post, hmem_post, hpc_post,
    hr12_post, hr13_post, hpres_post, hr_post, hw_post, hlen_post, hsp_post, htgt_post⟩ :=
    eval_post e m a hfit1 hfit2 hal1 hal2 hwin hba himg himgRead' hrw hAd.readPerm hAd.memory
      m_lp s_lp hb_lp hag_lp hmem_lp hpc_lp hr10_lp hr11_lp hr12_lp hr13_lp hpres_lp
  -- Epilogue 0x44..0x48
  obtain ⟨f, evs_ep, walk_ep, hf_pc, hf_pres, hf_r10, hf_mem, hr_ep, hw_ep, hlen_ep, hsp_ep, htgt_ep⟩ :=
    eval_epilogue e m a hfit_out hal_out htext hwin hba himg himgRead' hrw hAd.writePerm
      hAd.dataApart hAd.memory hAd.raEven
      m_post s_post hb_post hag_post hmem_post hpc_post hr12_post
      (if ref m a then 1#64 else 0#64) hr13_post hpres_post
  let evs := ([ev00, ev02, ev04] ++ evs_lp ++ evs_post) ++ evs_ep
  have hwalk : SailWalk e.canRead e.sail e.cpu f.sail f.cpu evs :=
    ((seg_pre.append seg_lp).append seg_post).toWalk walk_ep
  refine ⟨f, evs, hexec.symm ▸ hwalk, hf_pc, hf_pres, hf_r10, hf_mem, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [evs, dataBytes_append]
    have hsplit : [ev00, ev02, ev04] = [ev00] ++ [ev02] ++ [ev04] := rfl
    rw [hsplit]
    simp only [dataBytes_append, hdb_nil_00, hdb_nil_02, hdb_nil_04, hr_lp, hr_post, hr_ep,
      List.nil_append, List.append_nil]
    simp [expectedRawReads, List.filter_append]
  · simp only [evs, dataBytes_append]
    have hsplit : [ev00, ev02, ev04] = [ev00] ++ [ev02] ++ [ev04] := rfl
    rw [hsplit]
    simp only [dataBytes_append, hdb_nil_00, hdb_nil_02, hdb_nil_04, hw_lp, hw_post, hw_ep,
      List.nil_append, List.append_nil]
  · intro ev hev
    simp only [evs, List.mem_append] at hev
    rcases hev with ((h1 | h2) | h3) | h4
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl|rfl|rfl <;> rfl
    · exact htgt_lp ev h2
    · exact htgt_post ev h3
    · exact htgt_ep ev h4
  · intro ev hev
    simp only [evs, List.mem_append] at hev
    rcases hev with ((h1 | h2) | h3) | h4
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl|rfl|rfl <;> simp [ev00, ev02, ev04, hs1_sp, hs2_sp]
    · exact hsp_lp ev h2
    · exact hsp_post ev h3
    · exact hsp_ep ev h4
  · simp only [evs, List.length_append, List.length_cons, List.length_nil,
      hlen_lp, hlen_post, hlen_ep, expectedSteps]

/-! ## Top-level `Equal`, `PublicTrace`, and `nonVacuity` -/

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a hent hadm
  obtain ⟨f, evs, hwalk, hf_pc, hf_pres, hf_r10, hf_mem, hreads, hwrites, htgt, hsp, hlen⟩ :=
    eval_fn e m a hent hadm
  have hexecEq : e.execRun = SailWalk e.canRead := hadm.1.2.2.2.2.2.2
  have hfit1 : Fits a.data1 128 := hent.2.2.2.1
  have hfit2 : Fits a.data2 128 := hent.2.2.2.2.1
  have hfit_out : Fits a.out 8 := hent.2.2.2.2.2.1
  have h10 : f.cpu.reg 10#5 = 0#64 := hf_r10
  have hst : (project e f.cpu evs).status = Status.OK := by
    simp [project, h10, Status.OK]
  have hguar : spec.Guarantees .riscv64 stepBound (stack e) m a (project e f.cpu evs) :=
    { result := by
        refine ⟨hst, ?_, ?_⟩
        · split <;> decide
        · change u64At (fun p => f.cpu.mem p) a.out = if ref m a then 1 else 0
          have hmem_eq : (fun p => f.cpu.mem p) =
              store64Mem m (addr a.out) (if ref m a then 1#64 else 0#64) :=
            funext hf_mem
          rw [hmem_eq, u64At_store64Mem m a.out _ hfit_out]
          cases ref m a <;> decide
      writes := by
        intro p hp
        change p ∈ dataBytes e true evs at hp
        rw [hwrites, List.mem_filter] at hp
        exact Or.inl (rawRead8_mem_within hfit_out hp.1)
      reads := by
        intro p hp
        change p ∈ dataBytes e false evs at hp
        rw [hreads, List.mem_filter] at hp
        exact Or.inl (expectedRawReads_readable hfit1 hfit2 hp.1)
      unchanged := by
        intro p hnw _ _
        change f.cpu.mem p = m p
        rw [hf_mem p, store64Mem_outside m a.out _ hfit_out p hnw]
      rollback := fun hnz _ => absurd hst hnz
      noFailedEffects := fun hnz => absurd hst hnz
      calls := by
        intro c hc
        change c ∈ calls e evs at hc
        unfold calls at hc
        rw [List.mem_filterMap] at hc
        rcases hc with ⟨ev, hev, hmap⟩
        simp [htgt ev hev] at hmap
      effects := by simp [project, spec, IsSlashableAttestationData.spec]
      stack := by
        change stackUse e evs ≤ spec.stackBound .riscv64 m a
        rw [stackUse_eq_zero_of_sp e evs hsp]
        exact Nat.zero_le _
      steps := by
        change evs.length ≤ stepBound m a
        rw [hlen]
        exact expectedSteps_le_bound }
  have hret : Returned e f := ⟨hf_pc, hf_pres⟩
  refine ⟨⟨f, project e f.cpu evs, evs, hwalk, rfl⟩, ?_⟩
  intro f' run' ⟨evs', hwalk', hproj⟩
  rw [hexecEq] at hwalk hwalk'
  obtain ⟨hm_eq, hcpu_eq, hevs_eq⟩ := SailWalk.unique hwalk hwalk'
  have hf_eq : f' = f := by
    cases f'; cases hm_eq; cases hcpu_eq; rfl
  subst hf_eq; subst hevs_eq
  rw [hproj]
  exact ⟨hguar, hret⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 _ hadm1 hadm2 hpub hmem_agree hexec1 hexec2
  obtain ⟨f₁', evs1, hwalk1, _, _, _, _, hreads1, hwrites1, htgt1, _, hlen1⟩ :=
    eval_fn e₁ m₁ a hent1 hadm1
  obtain ⟨f₂', evs2, hwalk2, _, _, _, _, hreads2, hwrites2, htgt2, _, hlen2⟩ :=
    eval_fn e₂ m₂ a hent1 hadm2
  rcases hexec1 with ⟨evs1', hwalk1', hproj1⟩
  rcases hexec2 with ⟨evs2', hwalk2', hproj2⟩
  rw [hadm1.1.2.2.2.2.2.2] at hwalk1 hwalk1'
  rw [hadm2.1.2.2.2.2.2.2] at hwalk2 hwalk2'
  obtain ⟨_, hcpu1, hevs1⟩ := SailWalk.unique hwalk1 hwalk1'
  obtain ⟨_, hcpu2, hevs2⟩ := SailWalk.unique hwalk2 hwalk2'
  subst hevs1; subst hevs2
  rw [hproj1, hproj2]
  have hagree : ∀ p, spec.readable m₁ a p → m₁ p = m₂ p := fun p hp => hmem_agree p hp id
  have hfit1 : Fits a.data1 128 := hent1.2.2.2.1
  have hfit2 : Fits a.data2 128 := hent1.2.2.2.2.1
  have hcalls1 : calls e₁ evs1 = [] := by
    unfold calls; rw [List.filterMap_eq_nil_iff]
    intro ev hev; simp [htgt1 ev hev]
  have hcalls2 : calls e₂ evs2 = [] := by
    unfold calls; rw [List.filterMap_eq_nil_iff]
    intro ev hev; simp [htgt2 ev hev]
  refine ⟨?_, ?_, ?_, rfl, ?_⟩
  · change dataBytes e₁ false evs1 = dataBytes e₂ false evs2
    rw [hreads1, hreads2, pubFilter_eq hpub, expectedRawReads_congr hagree hfit1 hfit2]
  · change dataBytes e₁ true evs1 = dataBytes e₂ true evs2
    rw [hwrites1, hwrites2, pubFilter_eq hpub]
  · change calls e₁ evs1 = calls e₂ evs2
    rw [hcalls1, hcalls2]
  · change evs1.length = evs2.length
    rw [hlen1, hlen2, expectedSteps_congr hagree hfit1 hfit2]

section Witness

private def wBase : Addr := 0x80001000#64
private def wSp   : Addr := 0x80008000#64
private def wRa   : Addr := 0x80004000#64

private def wArgs : Args where
  data1 := 0x80020000
  data2 := 0x80030000
  out   := 0x80040000

private def wRefMem : Lantern.Reference.Memory := fun p =>
  if 0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + bytes0.size then
    linkedByte (p.toNat - 0x80001000)
  else 0#8

private def insertCode (m : Std.ExtHashMap Nat (BitVec 8)) (base : Nat) :
    Nat → Std.ExtHashMap Nat (BitVec 8)
  | 0 => m
  | n + 1 => (insertCode m base n).insert (base + n) (linkedByte n)

private def insertZeros (m : Std.ExtHashMap Nat (BitVec 8)) (base : Nat) :
    Nat → Std.ExtHashMap Nat (BitVec 8)
  | 0 => m
  | n + 1 => (insertZeros m base n).insert (base + n) 0#8

private theorem insertCode_get (m : Std.ExtHashMap Nat (BitVec 8)) (base : Nat) :
    ∀ n k, (insertCode m base n).get? k =
      if base ≤ k ∧ k < base + n then some (linkedByte (k - base)) else m.get? k
  | 0, k => by
    simp only [insertCode]
    split
    · omega
    · rfl
  | n + 1, k => by
    simp only [insertCode]
    change ((insertCode m base n).insert (base + n) (linkedByte n))[k]? = _
    rw [Std.ExtHashMap.getElem?_insert]
    change (if base + n == k then some (linkedByte n) else (insertCode m base n).get? k) = _
    rw [insertCode_get m base n k]
    by_cases hk : base + n = k
    · have h1 : base ≤ k ∧ k < base + (n + 1) := by omega
      have h2 : k - base = n := by omega
      simp [hk, h1, h2]
    · have hiff : (base ≤ k ∧ k < base + (n + 1)) ↔ (base ≤ k ∧ k < base + n) := by omega
      simp [hk, hiff]

private theorem insertZeros_get (m : Std.ExtHashMap Nat (BitVec 8)) (base : Nat) :
    ∀ n k, (insertZeros m base n).get? k =
      if base ≤ k ∧ k < base + n then some 0#8 else m.get? k
  | 0, k => by
    simp only [insertZeros]
    split
    · omega
    · rfl
  | n + 1, k => by
    simp only [insertZeros]
    change ((insertZeros m base n).insert (base + n) 0#8)[k]? = _
    rw [Std.ExtHashMap.getElem?_insert]
    change (if base + n == k then some 0#8 else (insertZeros m base n).get? k) = _
    rw [insertZeros_get m base n k]
    by_cases hk : base + n = k
    · have h1 : base ≤ k ∧ k < base + (n + 1) := by omega
      simp [hk, h1]
    · have hiff : (base ≤ k ∧ k < base + (n + 1)) ↔ (base ≤ k ∧ k < base + n) := by omega
      simp [hk, hiff]

private def wInitMem : Std.ExtHashMap Nat (BitVec 8) :=
  insertZeros (insertZeros (insertZeros (insertZeros (insertCode ∅ 0x80001000 bytes0.size)
    (0x80001000 + bytes0.size) 2) 0x80020000 128) 0x80030000 128) 0x80040000 8

private def wRegFn (r : Reg) : Addr :=
  if r = 1#5 then wRa
  else if r = 2#5 then wSp
  else if r = 10#5 then addr wArgs.data1
  else if r = 11#5 then addr wArgs.data2
  else if r = 12#5 then addr wArgs.out
  else 0#64

private def wCPU : CPU where
  pc := wBase
  regs := wRegFn
  mem := wRefMem

private def wCanRead (p : Addr) (n : Nat) : Bool :=
  (n == 1) &&
    ((0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + fetchTextBytes) ||
     (0x80020000 ≤ p.toNat ∧ p.toNat < 0x80020000 + 128) ||
     (0x80030000 ≤ p.toNat ∧ p.toNat < 0x80030000 + 128) ||
     (0x80040000 ≤ p.toNat ∧ p.toNat < 0x80040000 + 8))

private def wCanWrite (p : Addr) (n : Nat) : Bool :=
  (n == 1) && (0x80040000 ≤ p.toNat ∧ p.toNat < 0x80040000 + 8)

private theorem wInitMem_get (p : Addr) (hp : wCanRead p 1 = true) :
    wInitMem.get? p.toNat = some (wRefMem p) := by
  dsimp only [wInitMem, wRefMem]
  simp only [insertZeros_get, insertCode_get]
  simp only [wCanRead, beq_self_eq_true, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq] at hp
  have hsz : bytes0.size = 74 := bytes0_size
  have hfsz : fetchTextBytes = 76 := rfl
  rw [hfsz] at hp
  rw [hsz]
  rcases hp with ((hp | hp) | hp) | hp
  · by_cases hlt : p.toNat < 0x80001000 + 74
    · have h1 : ¬(0x80040000 ≤ p.toNat ∧ p.toNat < 0x80040000 + 8) := by omega
      have h2 : ¬(0x80030000 ≤ p.toNat ∧ p.toNat < 0x80030000 + 128) := by omega
      have h3 : ¬(0x80020000 ≤ p.toNat ∧ p.toNat < 0x80020000 + 128) := by omega
      have h4 : ¬(0x80001000 + 74 ≤ p.toNat ∧ p.toNat < 0x80001000 + 74 + 2) := by omega
      have h5 : 0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 74 := ⟨hp.1, hlt⟩
      simp [h1, h2, h3, h4, h5]
    · have h1 : ¬(0x80040000 ≤ p.toNat ∧ p.toNat < 0x80040000 + 8) := by omega
      have h2 : ¬(0x80030000 ≤ p.toNat ∧ p.toNat < 0x80030000 + 128) := by omega
      have h3 : ¬(0x80020000 ≤ p.toNat ∧ p.toNat < 0x80020000 + 128) := by omega
      have h4 : 0x80001000 + 74 ≤ p.toNat ∧ p.toNat < 0x80001000 + 74 + 2 := by omega
      have h5 : ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 74) := by omega
      simp [h1, h2, h3, h4, h5]
  · have h1 : ¬(0x80040000 ≤ p.toNat ∧ p.toNat < 0x80040000 + 8) := by omega
    have h2 : ¬(0x80030000 ≤ p.toNat ∧ p.toNat < 0x80030000 + 128) := by omega
    have h3 : 0x80020000 ≤ p.toNat ∧ p.toNat < 0x80020000 + 128 := hp
    have h5 : ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 74) := by omega
    simp [h1, h2, h3, h5]
  · have h1 : ¬(0x80040000 ≤ p.toNat ∧ p.toNat < 0x80040000 + 8) := by omega
    have h2 : 0x80030000 ≤ p.toNat ∧ p.toNat < 0x80030000 + 128 := hp
    have h5 : ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 74) := by omega
    simp [h1, h2, h5]
  · have h1 : 0x80040000 ≤ p.toNat ∧ p.toNat < 0x80040000 + 8 := hp
    have h5 : ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 74) := by omega
    simp [h1, h5]

private def wSail : SailMachine := scalarStateInit wCPU.pc wCPU.reg wInitMem

private theorem wSail_board : ScalarBoard wSail :=
  scalarStateInit_board wCPU.pc wCPU.reg wInitMem

private theorem wSail_regs : RegistersAgree wSail wCPU :=
  scalarStateInit_regsAgree wCPU wInitMem

private theorem wSail_ram : RAMAgrees wCanRead wRefMem wSail := fun p hp => wInitMem_get p hp

private def wEnv : Env where
  sail := wSail
  cpu := wCPU
  base := wBase
  textBytes := fetchTextBytes
  entryOffset := 0
  bound := 0
  calleeName := fun _ => ""
  view := StateAgrees wCanRead wSail wCPU
  board := ScalarBoard wSail ∧ ∀ q, wCanRead q 1 = true → RAMWindow q 1
  placed := RAMWindow wBase fetchTextBytes ∧ wBase.toNat % 4 = 0 ∧
    (∀ i < bytes0.size, wCPU.mem (wBase + BitVec.ofNat 64 i) = linkedByte i)
  imageRead := ∀ q, Within wBase.toNat fetchTextBytes q → wCanRead q 1 = true
  canRead := wCanRead
  canWrite := wCanWrite
  execRun := SailWalk wCanRead

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  have hBoardW : wEnv.board := by
    refine ⟨wSail_board, fun q hq => ?_⟩
    simp only [wCanRead, beq_self_eq_true, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq] at hq
    have hfsz : fetchTextBytes = 76 := rfl
    rw [hfsz] at hq
    rcases hq with ((hq | hq) | hq) | hq <;> exact ⟨by omega, by omega⟩
  have hViewW : wEnv.view := ⟨wSail_regs, wSail_ram⟩
  have hPlacedW : RAMWindow wBase fetchTextBytes ∧ wBase.toNat % 4 = 0 ∧
      (∀ i < bytes0.size, wCPU.mem (wBase + BitVec.ofNat 64 i) = linkedByte i) := by
    refine ⟨⟨by decide, by decide⟩, by decide, fun i hi => ?_⟩
    have hwb : wBase.toNat = 0x80001000 := by decide
    have hsz : bytes0.size = 74 := bytes0_size
    have hi' : i < 74 := hsz ▸ hi
    have hlo : 0x80001000 ≤ (wBase + BitVec.ofNat 64 i).toNat := by
      rw [BitVec.toNat_add, hwb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 0x80001000 + i < 2 ^ 64)]; omega
    have hhi : (wBase + BitVec.ofNat 64 i).toNat < 0x80001000 + 74 := by
      rw [BitVec.toNat_add, hwb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 0x80001000 + i < 2 ^ 64)]; omega
    have hsub : (wBase + BitVec.ofNat 64 i).toNat - 0x80001000 = i := by
      rw [BitVec.toNat_add, hwb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 0x80001000 + i < 2 ^ 64)]; omega
    dsimp only [wCPU, wRefMem]
    rw [ite_eq_left ⟨hlo, hsz ▸ hhi⟩, hsub]
  have hImgReadW : ∀ q, Within wEnv.base.toNat fetchTextBytes q → wEnv.canRead q 1 = true := by
    intro q hq
    simp only [wEnv, wCanRead, beq_self_eq_true, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]
    exact Or.inl (Or.inl (Or.inl hq))
  have hFixW : fixEnv wEnv := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hEntW : spec.entry wRefMem wArgs := by
    refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [Fits, Apart, ATTESTATION_DATA_BYTES, wArgs]
  refine ⟨wEnv, wRefMem, wArgs, hEntW, hFixW, ?_⟩
  refine ⟨hBoardW, hViewW, hPlacedW, hImgReadW, fun _ => rfl, rfl, by decide, ?_, ?_,
    by decide, rfl, ⟨by decide, by decide⟩, by decide, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    simp only [argsList, Lantern.Reference.IsSlashableAttestationData.argsList,
      List.length_cons, List.length_nil] at hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
      simp [wEnv, wCPU, CPU.reg, wRegFn, wArgs,
        Lantern.Reference.IsSlashableAttestationData.argsList, addr, Lantern.Reference.addr]
  · intro x hx
    simp only [Lantern.Reference.IsSlashableAttestationData.argsList,
      wArgs, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide
  · intro p hp
    exfalso
    simp only [Contract.stack, wEnv, wCPU, CPU.reg, wRegFn, wSp] at hp
    omega
  · intro p hp hImg
    change Within wArgs.out 8 p at hp
    unfold Within at hp; simp only [wArgs] at hp
    unfold Contract.image Within at hImg
    have hwb : wBase.toNat = 0x80001000 := by decide
    have hfsz : fetchTextBytes = 76 := rfl
    simp only [wEnv] at hImg; rw [hwb, hfsz] at hImg
    omega
  · intro p hp
    exfalso
    simp only [Contract.stack, wEnv, wCPU, CPU.reg, wRegFn, wSp] at hp
    omega
  · intro p hp
    simp only [wEnv, wCanRead, beq_self_eq_true, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]
    change Within wArgs.data1 128 p ∨ Within wArgs.data2 128 p at hp
    rcases hp with hp | hp <;> unfold Within at hp <;> simp [wArgs] at hp
    · exact Or.inl (Or.inl (Or.inr hp))
    · exact Or.inl (Or.inr hp)
  · intro p hp
    change Within wArgs.out 8 p at hp
    unfold Within at hp; simp only [wArgs] at hp
    refine ⟨?_, ?_⟩
    · simp only [wEnv, wCanRead, beq_self_eq_true, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]
      exact Or.inr hp
    · simp only [wEnv, wCanWrite, beq_self_eq_true, Bool.true_and, decide_eq_true_eq]
      exact hp

end Witness

end Lantern.RISCV64.lantern_is_slashable_attestation_data

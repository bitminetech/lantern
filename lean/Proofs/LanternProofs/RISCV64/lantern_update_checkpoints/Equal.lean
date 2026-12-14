import LanternReference.UpdateCheckpoints
import LanternModels.RISCV64
import LanternModels.RISCV64.lantern_update_checkpointsImage
import LanternProofs.RISCV64.Contract
import LanternProofs.RISCV64.Helpers
import LanternProofs.RISCV64.SailDataHelpers

/-!
RISC-V (`RV64GC`, LP64D) formal verification (`equal`, `publicTrace`, `nonVacuity`) for
`lantern_update_checkpoints` (`fork` object, 114 bytes / 29 instructions, 2 `R_RISCV_BRANCH`
relocations resolved, fetch-aligned span 116 bytes, presets `mainnet` and `minimal`,
all 8 forks `phase0`..`gloas`, `linux`).
-/
noncomputable section

namespace Lantern.RISCV64.lantern_update_checkpoints

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models.RISCV64
open Lantern.Models.RISCV64.lantern_update_checkpoints
open Lantern.Reference
open Lantern.Reference.UpdateCheckpoints
open Lantern.Contract
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

abbrev spec := Lantern.Reference.UpdateCheckpoints.spec

abbrev argsList := Lantern.Reference.UpdateCheckpoints.argsList

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 29

def textBytes : Nat := 114

/-- Fetch-aligned text span for Sail's 4-byte `Ext_Ziccif` fetch at `0x70` (`bytes0.size = 114`). -/
def fetchTextBytes : Nat := 116

private theorem bytes0_size : bytes0.size = 114 := by decide

/-- Resolve the 2 `R_RISCV_BRANCH` relocations in `relocations0`:
    - `0x0c`: `.local+0x38` (`+44`, `0x0108f063` -> `0x0308f663`: `bgeu a7, a6, +44`)
    - `0x44`: `.local+0x70` (`+44`, `0x0108f063` -> `0x0308f663`: `bgeu a7, a6, +44`) -/
private theorem relocations0_eq :
    relocations0 =
      [⟨0xc, ".local+0x38", "R_RISCV_BRANCH"⟩,
       ⟨0x44, ".local+0x70", "R_RISCV_BRANCH"⟩] := by decide

def linkedByte (i : Nat) : BitVec 8 :=
  if i = 0xd then 0xf6#8
  else if i = 0xf then 0x03#8
  else if i = 0x45 then 0xf6#8
  else if i = 0x47 then 0x03#8
  else BitVec.ofNat 8 bytes0[i]!.toNat

private abbrev rawHalf (off : Nat) : BitVec 16 :=
  (linkedByte (off + 1)).append (linkedByte off)

private abbrev rawWord (off : Nat) : BitVec 32 :=
  (((linkedByte (off + 3)).append (linkedByte (off + 2))).append
    (linkedByte (off + 1))).append (linkedByte off)

section
set_option maxRecDepth 200000
private theorem rw_00 : rawWord 0x00 = 0x01850693#32 := by decide
private theorem rw_04 : rawWord 0x04 = 0x0005b803#32 := by decide
private theorem rw_08 : rawWord 0x08 = 0x0006b883#32 := by decide
private theorem rw_0c : rawWord 0x0c = 0x0308f663#32 := by decide
private theorem rw_10 : rawWord 0x10 = 0x0005b803#32 := by decide
private theorem rw_14 : rawWord 0x14 = 0x0085b883#32 := by decide
private theorem rw_18 : rawWord 0x18 = 0x0106b023#32 := by decide
private theorem rw_1c : rawWord 0x1c = 0x0116b423#32 := by decide
private theorem rw_20 : rawWord 0x20 = 0x0105b803#32 := by decide
private theorem rw_24 : rawWord 0x24 = 0x0185b883#32 := by decide
private theorem rw_28 : rawWord 0x28 = 0x0106b823#32 := by decide
private theorem rw_2c : rawWord 0x2c = 0x0116bc23#32 := by decide
private theorem rw_30 : rawWord 0x30 = 0x0205b803#32 := by decide
private theorem rw_34 : rawWord 0x34 = 0x0306b023#32 := by decide
private theorem rw_38 : rawWord 0x38 = 0x04050693#32 := by decide
private theorem rw_3c : rawWord 0x3c = 0x00063803#32 := by decide
private theorem rw_40 : rawWord 0x40 = 0x0006b883#32 := by decide
private theorem rw_44 : rawWord 0x44 = 0x0308f663#32 := by decide
private theorem rw_48 : rawWord 0x48 = 0x00063803#32 := by decide
private theorem rw_4c : rawWord 0x4c = 0x00863883#32 := by decide
private theorem rw_50 : rawWord 0x50 = 0x0106b023#32 := by decide
private theorem rw_54 : rawWord 0x54 = 0x0116b423#32 := by decide
private theorem rw_58 : rawWord 0x58 = 0x01063803#32 := by decide
private theorem rw_5c : rawWord 0x5c = 0x01863883#32 := by decide
private theorem rw_60 : rawWord 0x60 = 0x0106b823#32 := by decide
private theorem rw_64 : rawWord 0x64 = 0x0116bc23#32 := by decide
private theorem rw_68 : rawWord 0x68 = 0x02063803#32 := by decide
private theorem rw_6c : rawWord 0x6c = 0x0306b023#32 := by decide
private theorem rh_70 : rawHalf 0x70 = 0x8082#16 := by decide

private theorem nrvc_at (off : Nat)
    (hoff : off = 0x00 ∨ off = 0x04 ∨ off = 0x08 ∨ off = 0x0c ∨ off = 0x10 ∨ off = 0x14 ∨
      off = 0x18 ∨ off = 0x1c ∨ off = 0x20 ∨ off = 0x24 ∨ off = 0x28 ∨ off = 0x2c ∨
      off = 0x30 ∨ off = 0x34 ∨ off = 0x38 ∨ off = 0x3c ∨ off = 0x40 ∨ off = 0x44 ∨
      off = 0x48 ∨ off = 0x4c ∨ off = 0x50 ∨ off = 0x54 ∨ off = 0x58 ∨ off = 0x5c ∨
      off = 0x60 ∨ off = 0x64 ∨ off = 0x68 ∨ off = 0x6c) :
    isRVC (rawHalf off) = false := by
  rcases hoff with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl <;> decide
end

private abbrev iAddi24 : instruction := .Make_instruction_I (.ITYPE (0x018#12, .Regidx 10#5, .Regidx 13#5, .ADDI))
private abbrev iAddi64 : instruction := .Make_instruction_I (.ITYPE (0x040#12, .Regidx 10#5, .Regidx 13#5, .ADDI))
private abbrev iLdSrc (src dst : Reg) (imm : BitVec 12) : instruction :=
  .Make_instruction_L (.LOAD (imm, .Regidx src, .Regidx dst, false, 8))
private abbrev iLdDst0 : instruction := .Make_instruction_L (.LOAD (0#12, .Regidx 13#5, .Regidx 17#5, false, 8))
private abbrev iBgeu   : instruction := .Make_instruction_B (.BTYPE (44#13, .Regidx 16#5, .Regidx 17#5, .BGEU))
private abbrev iSdDst (src : Reg) (imm : BitVec 12) : instruction :=
  .Make_instruction_S (.STORE (imm, .Regidx src, .Regidx 13#5, 8))
private abbrev iJr     : instruction := .Make_instruction_C (.C_JR (.Regidx 1#5))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_iAddi24 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode 0x01850693#32).run m = .ok iAddi24 m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_iAddi64 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode 0x04050693#32).run m = .ok iAddi64 m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_iLdSrc0_11 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode 0x0005b803#32).run m = .ok (iLdSrc 11#5 16#5 0#12) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_iLdSrc8_11 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode 0x0085b883#32).run m = .ok (iLdSrc 11#5 17#5 8#12) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_iLdSrc16_11 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode 0x0105b803#32).run m = .ok (iLdSrc 11#5 16#5 16#12) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_iLdSrc24_11 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode 0x0185b883#32).run m = .ok (iLdSrc 11#5 17#5 24#12) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_iLdSrc32_11 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode 0x0205b803#32).run m = .ok (iLdSrc 11#5 16#5 32#12) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_iLdSrc0_12 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode 0x00063803#32).run m = .ok (iLdSrc 12#5 16#5 0#12) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_iLdSrc8_12 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode 0x00863883#32).run m = .ok (iLdSrc 12#5 17#5 8#12) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_iLdSrc16_12 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode 0x01063803#32).run m = .ok (iLdSrc 12#5 16#5 16#12) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_iLdSrc24_12 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode 0x01863883#32).run m = .ok (iLdSrc 12#5 17#5 24#12) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_iLdSrc32_12 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode 0x02063803#32).run m = .ok (iLdSrc 12#5 16#5 32#12) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_iLdDst0 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode 0x0006b883#32).run m = .ok iLdDst0 m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_iBgeu (m : SailMachine) (hb : BareMachine m) :
    (ext_decode 0x0308f663#32).run m = .ok iBgeu m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_iSd0 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode 0x0106b023#32).run m = .ok (iSdDst 16#5 0#12) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_iSd8 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode 0x0116b423#32).run m = .ok (iSdDst 17#5 8#12) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_iSd16 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode 0x0106b823#32).run m = .ok (iSdDst 16#5 16#12) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_iSd24 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode 0x0116bc23#32).run m = .ok (iSdDst 17#5 24#12) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_iSd32 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode 0x0306b023#32).run m = .ok (iSdDst 16#5 32#12) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_iJr (m : SailMachine) (hb : BareMachine m) :
    (ext_decode_compressed 0x8082#16).run m = .ok iJr m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg,
    zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb,
    BitVec.extractLsb, run_zca_ok m hb]

/-! ## Symbolic Transitions & `GenericSailWalk` -/

def CodePlaced (base : Addr) (mem : Lantern.Reference.Memory) : Prop :=
  RAMWindow base fetchTextBytes ∧ base.toNat % 4 = 0 ∧
  ∀ i < textBytes, mem (base + BitVec.ofNat 64 i) = linkedByte i

def instRet : instruction → Bool
  | .Make_instruction_C (.C_JR (.Regidx 1#5)) => true
  | _ => false

def dataAccessesAt (s : CPU) : instruction → List DataAccess
  | .Make_instruction_L (.LOAD (imm, .Regidx base, _, false, 8)) =>
      [⟨false, s.reg base + imm.signExtend 64, 8⟩]
  | .Make_instruction_S (.STORE (imm, _, .Regidx base, 8)) =>
      [⟨true, s.reg base + imm.signExtend 64, 8⟩]
  | _ => []

def cpuStep (s : CPU) : instruction → CPU
  | .Make_instruction_I (.ITYPE (imm, .Regidx rs1, .Regidx rd, .ADDI)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg rs1 + imm.signExtend 64)
  | .Make_instruction_L (.LOAD (imm, .Regidx rs1, .Regidx rd, false, 8)) =>
      cpuPut (cpuAdvance s 4) rd (read64Mem s.mem (s.reg rs1 + imm.signExtend 64))
  | .Make_instruction_B (.BTYPE (imm, .Regidx rs2, .Regidx rs1, .BGEU)) =>
      if (s.reg rs2).toNat ≤ (s.reg rs1).toNat then { s with pc := s.pc + imm.signExtend 64 } else cpuAdvance s 4
  | .Make_instruction_S (.STORE (imm, .Regidx rs2, .Regidx rs1, 8)) =>
      { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg rs1 + imm.signExtend 64) (s.reg rs2) }
  | .Make_instruction_C (.C_JR (.Regidx 1#5)) =>
      { s with pc := s.reg 1#5 &&& ~~~(1 : Addr) }
  | _ => s

private theorem cpuStep_addi24 (s : CPU) :
    cpuStep s iAddi24 = cpuPut (cpuAdvance s 4) 13#5 (s.reg 10#5 + 24#64) := rfl
private theorem cpuStep_addi64 (s : CPU) :
    cpuStep s iAddi64 = cpuPut (cpuAdvance s 4) 13#5 (s.reg 10#5 + 64#64) := rfl
private theorem cpuStep_ldSrc (s : CPU) (src dst : Reg) (imm : BitVec 12) :
    cpuStep s (iLdSrc src dst imm) = cpuPut (cpuAdvance s 4) dst (read64Mem s.mem (s.reg src + imm.signExtend 64)) := rfl
private theorem cpuStep_ldDst0 (s : CPU) :
    cpuStep s iLdDst0 = cpuPut (cpuAdvance s 4) 17#5 (read64Mem s.mem (s.reg 13#5 + 0#64)) := rfl
private theorem cpuStep_bgeu (s : CPU) :
    cpuStep s iBgeu =
      if (s.reg 16#5).toNat ≤ (s.reg 17#5).toNat then { s with pc := s.pc + 44#64 } else cpuAdvance s 4 := rfl
private theorem cpuStep_sdDst (s : CPU) (src : Reg) (imm : BitVec 12) :
    cpuStep s (iSdDst src imm) =
      { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg 13#5 + imm.signExtend 64) (s.reg src) } := rfl
private theorem cpuStep_jr (s : CPU) :
    cpuStep s iJr = { s with pc := s.reg 1#5 &&& ~~~(1 : Addr) } := rfl

abbrev SailWalk := GenericSailWalk instRet dataAccessesAt cpuStep

private theorem SailWalk.unique {canRead : Addr → Nat → Bool}
    {m m₁' m₂' : SailMachine} {s s₁' s₂' : CPU} {evs₁ evs₂ : List Event}
    (w₁ : SailWalk canRead m s m₁' s₁' evs₁)
    (w₂ : SailWalk canRead m s m₂' s₂' evs₂) :
    m₁' = m₂' ∧ s₁' = s₂' ∧ evs₁ = evs₂ :=
  GenericSailWalk.unique w₁ w₂

def HasImage (e : Env) : Prop :=
  e.textBytes = textBytes ∧
  e.entryOffset = 0 ∧
  e.view = StateAgrees e.canRead e.sail e.cpu ∧
  e.board = (ScalarBoard e.sail ∧ ∀ q, e.canRead q 1 = true → RAMWindow q 1) ∧
  e.placed = CodePlaced e.base e.cpu.mem ∧
  e.imageRead = (∀ q, Within e.base.toNat fetchTextBytes q → e.canRead q 1 = true) ∧
  e.execRun = SailWalk e.canRead

def machine : Lantern.Contract.Machine Args :=
  Lantern.Proofs.RISCV64.Contract.machine spec argsList HasImage

/-! ## Code Fetch, Memory & Register Helpers -/

private theorem read64Mem_extractLsb_byte (m : Lantern.Reference.Memory) (s : Nat) (hs : Fits s 8)
    (j : Nat) (hj : j < 8) :
    (read64Mem m (addr s)).extractLsb' (8 * j) 8 = m (addr (s + j)) := by
  have ha : ∀ k < 8, addr s + BitVec.ofNat 64 k = addr (s + k) := fun k hk =>
    addr_add_nat s k (by unfold Fits at hs; omega)
  simp only [read64Mem, ha 1 (by omega), ha 2 (by omega), ha 3 (by omega),
    ha 4 (by omega), ha 5 (by omega), ha 6 (by omega), ha 7 (by omega)]
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have happ : ∀ {n m} (x : BitVec n) (y : BitVec m), x.append y = x ++ y := fun _ _ => rfl
  simp only [BitVec.getLsbD_extractLsb', happ, BitVec.getLsbD_append]
  have hjc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  have hkc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases hjc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hkc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp

private theorem ramWindow_8_of_pointwise {canRead : Addr → Nat → Bool}
    (hram : ∀ q, canRead q 1 = true → RAMWindow q 1)
    (a : Nat) (hfit : Fits a 8)
    (hall : ∀ j < 8, canRead (addr a + BitVec.ofNat 64 j) 1 = true) :
    RAMWindow (addr a) 8 := by
  have h0 := hram _ (hall 0 (by omega))
  have h7 := hram _ (hall 7 (by omega))
  rw [BitVec.add_zero] at h0
  have ha7 : (addr a + BitVec.ofNat 64 7).toNat = (addr a).toNat + 7 := by
    rw [addr_add_nat a 7 (by unfold Fits at hfit; omega)]
    simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by unfold Fits at hfit; omega : a < 2 ^ 64),
      Nat.mod_eq_of_lt (by unfold Fits at hfit; omega : a + 7 < 2 ^ 64)]
  have h72 := h7.2
  rw [ha7] at h72
  exact ⟨h0.1, by omega⟩

private theorem mask1_eq_of_even (a : Addr) (heven : a.toNat % 2 = 0) :
    a &&& ~~~(1 : Addr) = a := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not]
  by_cases hi0 : i = 0
  · subst hi0
    have h0 : a[0] = false := by
      simpa [BitVec.getElem_eq_testBit_toNat] using Nat.mod_two_eq_zero_iff_testBit_zero.mp heven
    simp [h0]
  · simp [hi0, hi]

private theorem code_readValue_2 {base : Addr} {mem : Lantern.Reference.Memory}
    (hpl : CodePlaced base mem) {off : Nat} (hoff : off + 2 ≤ textBytes) :
    readValue mem (base + BitVec.ofNat 64 off) 2 = rawHalf off := by
  rw [readValue_two, read16Mem]
  have h0 := hpl.2.2 off (by omega)
  have h1 := hpl.2.2 (off + 1) (by omega)
  have had : base + BitVec.ofNat 64 off + 1#64 = base + BitVec.ofNat 64 (off + 1) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [had, h0, h1]

private theorem code_readValue_4 {base : Addr} {mem : Lantern.Reference.Memory}
    (hpl : CodePlaced base mem) {off : Nat} (hoff : off + 4 ≤ textBytes) :
    readValue mem (base + BitVec.ofNat 64 off) 4 = rawWord off := by
  rw [readValue_four, read32Mem]
  have h0 := hpl.2.2 off (by omega)
  have h1 := hpl.2.2 (off + 1) (by omega)
  have h2 := hpl.2.2 (off + 2) (by omega)
  have h3 := hpl.2.2 (off + 3) (by omega)
  have ha1 : base + BitVec.ofNat 64 off + 1#64 = base + BitVec.ofNat 64 (off + 1) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have ha2 : base + BitVec.ofNat 64 off + 2#64 = base + BitVec.ofNat 64 (off + 2) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have ha3 : base + BitVec.ofNat 64 off + 3#64 = base + BitVec.ofNat 64 (off + 3) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [ha1, ha2, ha3, h0, h1, h2, h3]

private theorem canReadSpan_of_all {canRead : Addr → Nat → Bool}
    (a : Addr) (n : Nat) (h : ∀ j < n, canRead (a + BitVec.ofNat 64 j) 1 = true) :
    canReadSpan canRead a n = true := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    simp only [canReadSpan, Bool.and_eq_true]
    refine ⟨by simpa using h 0 (by omega), ih (a + 1#64) (fun j hj => ?_)⟩
    have hadd : a + 1#64 + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (j + 1) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm 1 j]
    rw [hadd]
    exact h (j + 1) (by omega)

private theorem code_canReadSpan {base : Addr} {canRead : Addr → Nat → Bool}
    (him : ∀ q, Within base.toNat fetchTextBytes q → canRead q 1 = true)
    (hwin : RAMWindow base fetchTextBytes)
    {off n : Nat} (hoff : off + n ≤ fetchTextBytes) :
    canReadSpan canRead (base + BitVec.ofNat 64 off) n = true := by
  apply canReadSpan_of_all
  intro j hj
  apply him
  have hadd : base + BitVec.ofNat 64 off + BitVec.ofNat 64 j = base + BitVec.ofNat 64 (off + j) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [hadd]
  have hno := hwin.noWrap
  have hsum : base.toNat + (off + j) < 2 ^ 64 := by omega
  have hoj : off + j < 2 ^ 64 := by omega
  unfold Within
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoj, Nat.mod_eq_of_lt hsum]
  omega

private theorem pc_mod2_zero {base : Addr} (_hal : base.toNat % 4 = 0)
    {off : Nat} (heven : off % 2 = 0)
    (hwin : RAMWindow base fetchTextBytes) (hoff : off < fetchTextBytes) :
    (base + BitVec.ofNat 64 off).toNat % 2 = 0 := by
  have hno := hwin.noWrap
  have hoff64 : off < 2 ^ 64 := by omega
  have hsum : base.toNat + off < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoff64, Nat.mod_eq_of_lt hsum]
  omega

private theorem mod2_add_even {a b : Addr} (ha : a.toNat % 2 = 0) (hb : b.toNat % 2 = 0) :
    (a + b).toNat % 2 = 0 := by
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64)]
  omega

private theorem access0_of_mod2 {a : Addr} (h : a.toNat % 2 = 0) :
    Sail.BitVec.access a 0 = 0#1 := by
  have hb : a[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]
    simp [h]
  exact congrArg BitVec.ofBool hb

private def pubFilter (e : Env) (p : Lantern.Reference.Address) : Bool :=
  !decide (Contract.stack e p) && !decide (Contract.image e p)

private theorem pubFilter_eq {e₁ e₂ : Env} (hpub : SamePublic e₁ e₂) :
    pubFilter e₁ = pubFilter e₂ := by
  funext p
  simp only [pubFilter]
  have hr2 : e₁.cpu.reg 2#5 = e₂.cpu.reg 2#5 := hpub.2.2.2.2.2.2.1
  have hs : Contract.stack e₁ p ↔ Contract.stack e₂ p := by
    simp [Contract.stack, hpub.2.2.2.1, hr2]
  have hi : Contract.image e₁ p ↔ Contract.image e₂ p := by
    simp [Contract.image, hpub.1, hpub.2.1]
  simp only [decide_eq_decide.mpr hs, decide_eq_decide.mpr hi]

private theorem lp64d_preserved_ne {r : Nat} (hr : r ∈ lp64dPreservedRegs) :
    BitVec.ofNat 5 r ≠ 0#5 ∧ BitVec.ofNat 5 r ≠ 10#5 ∧ BitVec.ofNat 5 r ≠ 13#5 ∧
    BitVec.ofNat 5 r ≠ 16#5 ∧ BitVec.ofNat 5 r ≠ 17#5 := by
  simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro h; have ht := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at ht; omega)

private theorem cpuPut_reg_ne (s : CPU) {r r' : Reg} (h0 : r' ≠ 0#5) (hne : r' ≠ r) (v : Addr) :
    (cpuPut s r v).reg r' = s.reg r' := by
  rw [cpuPut_reg, ite_eq_right (by simpa using h0), ite_eq_right hne]

private theorem cpuPut_reg_eq (s : CPU) {r : Reg} (h0 : r ≠ 0#5) (v : Addr) :
    (cpuPut s r v).reg r = v := by
  rw [cpuPut_reg, ite_eq_right (by simpa using h0), ite_eq_left rfl]

private theorem dataBytes_eq_filter (e : Env) (write : Bool) (evs : List Event) :
    Contract.dataBytes e write evs =
      (((evs.flatMap Event.accesses).filter fun a => a.write == write).flatMap
        DataAccess.addresses).filter (pubFilter e) := rfl

private theorem dataBytes_append (e : Env) (write : Bool) (xs ys : List Event) :
    Contract.dataBytes e write (xs ++ ys) =
      Contract.dataBytes e write xs ++ Contract.dataBytes e write ys := by
  simp [Contract.dataBytes, List.flatMap_append, List.filter_append]

private theorem calls_append (e : Env) (xs ys : List Event) :
    Contract.calls e (xs ++ ys) = Contract.calls e xs ++ Contract.calls e ys := by
  simp [Contract.calls, List.filterMap_append]

private theorem dataBytes_nil (e : Env) (w : Bool) : Contract.dataBytes e w [] = [] := rfl

private theorem dataBytes_of_read8 (e : Env) (a : BitVec 64) (ev : Event) (evs : List Event)
    (h : ev.accesses = [⟨false, a, 8⟩]) :
    Contract.dataBytes e false (ev :: evs) =
      ((List.range 8).map fun j => a + BitVec.ofNat 64 j).filter (pubFilter e) ++
        Contract.dataBytes e false evs ∧
    Contract.dataBytes e true (ev :: evs) = Contract.dataBytes e true evs := by
  constructor
  · simp only [dataBytes_eq_filter, List.flatMap_cons, h, List.filter_append,
      show (([{ write := false, address := a, bytes := 8 }] : List DataAccess).filter fun x => x.write == false) =
        [⟨false, a, 8⟩] from rfl,
      List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, DataAccess.addresses]
  · simp only [dataBytes_eq_filter, List.flatMap_cons, h, List.filter_append,
      show (([{ write := false, address := a, bytes := 8 }] : List DataAccess).filter fun x => x.write == true) =
        [] from rfl,
      List.nil_append]

private theorem dataBytes_of_write8 (e : Env) (a : BitVec 64) (ev : Event) (evs : List Event)
    (h : ev.accesses = [⟨true, a, 8⟩]) :
    Contract.dataBytes e true (ev :: evs) =
      ((List.range 8).map fun j => a + BitVec.ofNat 64 j).filter (pubFilter e) ++
        Contract.dataBytes e true evs ∧
    Contract.dataBytes e false (ev :: evs) = Contract.dataBytes e false evs := by
  constructor
  · simp only [dataBytes_eq_filter, List.flatMap_cons, h, List.filter_append,
      show (([{ write := true, address := a, bytes := 8 }] : List DataAccess).filter fun x => x.write == true) =
        [⟨true, a, 8⟩] from rfl,
      List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, DataAccess.addresses]
  · simp only [dataBytes_eq_filter, List.flatMap_cons, h, List.filter_append,
      show (([{ write := true, address := a, bytes := 8 }] : List DataAccess).filter fun x => x.write == false) =
        [] from rfl,
      List.nil_append]

private theorem dataBytes_of_empty (e : Env) (w : Bool) (ev : Event) (evs : List Event)
    (h : ev.accesses = []) :
    Contract.dataBytes e w (ev :: evs) = Contract.dataBytes e w evs := by
  simp only [dataBytes_eq_filter, List.flatMap_cons, h, List.nil_append]

private theorem readLE_congr_mem (m₁ m₂ : Lantern.Reference.Memory) (base : Nat) :
    ∀ w off, (∀ j < w, m₁ (addr (base + off + j)) = m₂ (addr (base + off + j))) →
      readLE m₁ (base + off) w = readLE m₂ (base + off) w
  | 0, _, _ => rfl
  | w + 1, off, hb => by
    have ih := readLE_congr_mem m₁ m₂ base w (off + 1) (fun j hj => by
      have h1 := hb (j + 1) (by omega)
      rwa [show base + off + (j + 1) = base + (off + 1) + j by omega] at h1)
    have h0 := hb 0 (by omega)
    simp only [Nat.add_zero] at h0
    have hbyte : byteAt m₁ (base + off) = byteAt m₂ (base + off) := UInt8.eq_of_toBitVec_eq h0
    simp only [readLE, Nat.add_assoc, hbyte, ih]

private theorem read64Mem_congr (m₁ m₂ : Lantern.Reference.Memory) (base : Nat) (hfit : Fits base 8)
    (hb : ∀ j < 8, m₁ (addr (base + j)) = m₂ (addr (base + j))) :
    read64Mem m₁ (addr base) = read64Mem m₂ (addr base) := by
  have ha : ∀ k < 8, addr base + BitVec.ofNat 64 k = addr (base + k) := fun k hk =>
    addr_add_nat base k (by unfold Fits at hfit; omega)
  simp only [read64Mem, ha 1 (by omega), ha 2 (by omega), ha 3 (by omega),
    ha 4 (by omega), ha 5 (by omega), ha 6 (by omega), ha 7 (by omega)]
  have h0 := hb 0 (by omega); simp only [Nat.add_zero] at h0
  rw [h0, hb 1 (by omega), hb 2 (by omega), hb 3 (by omega),
    hb 4 (by omega), hb 5 (by omega), hb 6 (by omega), hb 7 (by omega)]

/-! ## Generic Step Lemmas (`step_addi`, `step_load`, `step_store`, `step_bgeu`, `step_jr`) -/

private theorem step_addi_imm {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (offPC : Nat) (hoff4 : offPC + 4 ≤ textBytes) (hmod : offPC % 2 = 0)
    (word : BitVec 32) (hw : rawWord offPC = word)
    (hnrvc_w : isRVC (word.extractLsb' 0 16) = false)
    (imm : BitVec 12) (imm64 : Addr) (himm : imm.signExtend 64 = imm64)
    (rs1 rd : Reg)
    (hdec : (ext_decode word).run m = .ok (.Make_instruction_I (.ITYPE (imm, .Regidx rs1, .Regidx rd, .ADDI))) m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced base s.mem)
    (him : ∀ q, Within base.toNat fetchTextBytes q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 offPC) :
    ∃ m', stepScalar.run m = .ok (some (.Make_instruction_I (.ITYPE (imm, .Regidx rs1, .Regidx rd, .ADDI)))) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuPut (cpuAdvance s 4) rd (s.reg rs1 + imm64)) := by
  have hread4 : readValue s.mem s.pc 4 = word := by
    rw [hpc]; exact (code_readValue_4 hpl hoff4).trans hw
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    have hlow : word.extractLsb' 0 16 = rawHalf offPC := by
      rw [← hw]; apply BitVec.eq_of_getLsbD_eq; intro k hk
      have happ : ∀ {n m} (x : BitVec n) (y : BitVec m), x.append y = x ++ y := fun _ _ => rfl
      simp only [rawWord, rawHalf, BitVec.getLsbD_extractLsb', happ, BitVec.getLsbD_append]
      have hkc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨
          k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 := by omega
      rcases hkc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rw [hpc, code_readValue_2 hpl (by omega), ← hlow]; exact hnrvc_w
  have hwin4 : RAMWindow s.pc 4 := hpc ▸ hpl.1.offset (by unfold fetchTextBytes; unfold textBytes at hoff4; omega)
  have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 hmod hpl.1 (by unfold fetchTextBytes; unfold textBytes at hoff4; omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by unfold fetchTextBytes; unfold textBytes at hoff4; omega)
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by unfold fetchTextBytes; unfold textBytes at hoff4; omega)
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := fun _ => by
    rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact code_canReadSpan him hpl.1 (by unfold fetchTextBytes; unfold textBytes at hoff4; omega)
  let inst : instruction := .Make_instruction_I (.ITYPE (imm, .Regidx rs1, .Regidx rd, .ADDI))
  have hexec : (executeSupported inst).run (setNextPC m (cpuAdvance s 4).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (cpuAdvance s 4).pc) rd (s.reg rs1 + imm64)) := by
    have he := exec_ITYPE (setNextPC m (cpuAdvance s 4).pc) s (hagree.regs.next (cpuAdvance s 4).pc) imm rs1 rd .ADDI
    simpa [inst, himm] using he
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr m s hagree hboard 4 inst rd (s.reg rs1 + imm64) hexec
  exact ⟨m', stepScalar_base m m' s hagree hboard hmod2 hwin4 hmap4 hmap2a hmap2b
    word hread4 hnrvc inst hdec hret, hb', hag'⟩

private theorem step_load_off {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (offPC : Nat) (hoff4 : offPC + 4 ≤ textBytes) (hmod : offPC % 2 = 0)
    (word : BitVec 32) (hw : rawWord offPC = word)
    (hnrvc_w : isRVC (word.extractLsb' 0 16) = false)
    (imm : BitVec 12) (imm64 : Addr) (himm : imm.signExtend 64 = imm64)
    (src dst : Reg) (targetNat : Nat)
    (hdec : (ext_decode word).run m = .ok (iLdSrc src dst imm) m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced base s.mem)
    (him : ∀ q, Within base.toNat fetchTextBytes q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 offPC)
    (htarg : s.reg src + imm64 = addr targetNat)
    (hfit_t : Fits targetNat 8) (hal_t : targetNat % 8 = 0)
    (hwin_t : RAMWindow (addr targetNat) 8)
    (hspan_t : canReadSpan canRead (addr targetNat) 8 = true) :
    ∃ m', stepScalar.run m = .ok (some (iLdSrc src dst imm)) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuPut (cpuAdvance s 4) dst (read64Mem s.mem (s.reg src + imm64))) := by
  have hread4 : readValue s.mem s.pc 4 = word := by
    rw [hpc]; exact (code_readValue_4 hpl hoff4).trans hw
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    have hlow : word.extractLsb' 0 16 = rawHalf offPC := by
      rw [← hw]; apply BitVec.eq_of_getLsbD_eq; intro k hk
      have happ : ∀ {n m} (x : BitVec n) (y : BitVec m), x.append y = x ++ y := fun _ _ => rfl
      simp only [rawWord, rawHalf, BitVec.getLsbD_extractLsb', happ, BitVec.getLsbD_append]
      have hkc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨
          k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 := by omega
      rcases hkc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rw [hpc, code_readValue_2 hpl (by omega), ← hlow]; exact hnrvc_w
  have hwin4 : RAMWindow s.pc 4 := hpc ▸ hpl.1.offset (by unfold fetchTextBytes; unfold textBytes at hoff4; omega)
  have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 hmod hpl.1 (by unfold fetchTextBytes; unfold textBytes at hoff4; omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by unfold fetchTextBytes; unfold textBytes at hoff4; omega)
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by unfold fetchTextBytes; unfold textBytes at hoff4; omega)
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := fun _ => by
    rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact code_canReadSpan him hpl.1 (by unfold fetchTextBytes; unfold textBytes at hoff4; omega)
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  have hea : s.reg src + imm.signExtend 64 = addr targetNat := by rw [himm, htarg]
  have hal_a : (s.reg src + imm.signExtend 64).toNat % 8 = 0 := by
    rw [hea]; simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by unfold Fits at hfit_t; omega : targetNat < 2 ^ 64), hal_t]
  have hexec : (executeSupported (iLdSrc src dst imm)).run next =
      .ok (.Retire_Success ()) (writeGpr next dst (read64Mem s.mem (s.reg src + imm.signExtend 64))) := by
    exact execute_LOAD8_RAM next s src dst imm
      (hboard.of_system (SystemRegistersAgree.setNextPC m pc'))
      (hagree.regs.next pc') (hagree.ram.of_mem_eq rfl) (hea ▸ hwin_t) hal_a (hea ▸ hspan_t)
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_gpr m s hagree hboard 4 (iLdSrc src dst imm) dst (read64Mem s.mem (s.reg src + imm.signExtend 64)) hexec
  have hag'' : StateAgrees canRead m' (cpuPut (cpuAdvance s 4) dst (read64Mem s.mem (s.reg src + imm64))) :=
    himm ▸ hag'
  exact ⟨m', stepScalar_base m m' s hagree hboard hmod2 hwin4 hmap4 hmap2a hmap2b
    word hread4 hnrvc (iLdSrc src dst imm) hdec hret, hb', hag''⟩

private theorem step_store_off {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (offPC : Nat) (hoff4 : offPC + 4 ≤ textBytes) (hmod : offPC % 2 = 0)
    (word : BitVec 32) (hw : rawWord offPC = word)
    (hnrvc_w : isRVC (word.extractLsb' 0 16) = false)
    (imm : BitVec 12) (imm64 : Addr) (himm : imm.signExtend 64 = imm64)
    (src : Reg) (targetNat : Nat)
    (hdec : (ext_decode word).run m = .ok (iSdDst src imm) m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced base s.mem)
    (him : ∀ q, Within base.toNat fetchTextBytes q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 offPC)
    (htarg : s.reg 13#5 + imm64 = addr targetNat)
    (hfit_t : Fits targetNat 8) (hal_t : targetNat % 8 = 0)
    (hwin_t : RAMWindow (addr targetNat) 8) :
    ∃ m', stepScalar.run m = .ok (some (iSdDst src imm)) m' ∧
      ScalarBoard m' ∧
      StateAgrees canRead m' { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg 13#5 + imm64) (s.reg src) } := by
  have hread4 : readValue s.mem s.pc 4 = word := by
    rw [hpc]; exact (code_readValue_4 hpl hoff4).trans hw
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    have hlow : word.extractLsb' 0 16 = rawHalf offPC := by
      rw [← hw]; apply BitVec.eq_of_getLsbD_eq; intro k hk
      have happ : ∀ {n m} (x : BitVec n) (y : BitVec m), x.append y = x ++ y := fun _ _ => rfl
      simp only [rawWord, rawHalf, BitVec.getLsbD_extractLsb', happ, BitVec.getLsbD_append]
      have hkc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨
          k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 := by omega
      rcases hkc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rw [hpc, code_readValue_2 hpl (by omega), ← hlow]; exact hnrvc_w
  have hwin4 : RAMWindow s.pc 4 := hpc ▸ hpl.1.offset (by unfold fetchTextBytes; unfold textBytes at hoff4; omega)
  have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 hmod hpl.1 (by unfold fetchTextBytes; unfold textBytes at hoff4; omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by unfold fetchTextBytes; unfold textBytes at hoff4; omega)
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by unfold fetchTextBytes; unfold textBytes at hoff4; omega)
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := fun _ => by
    rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact code_canReadSpan him hpl.1 (by unfold fetchTextBytes; unfold textBytes at hoff4; omega)
  have hea : s.reg 13#5 + imm.signExtend 64 = addr targetNat := by rw [himm, htarg]
  have hal_a : (s.reg 13#5 + imm.signExtend 64).toNat % 8 = 0 := by
    rw [hea]; simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by unfold Fits at hfit_t; omega : targetNat < 2 ^ 64), hal_t]
  obtain ⟨m', hret, hb', hag'⟩ := retire_store_8 m s hagree hboard src 13#5 imm (hea ▸ hwin_t) hal_a
  have hag'' : StateAgrees canRead m'
      { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg 13#5 + imm64) (s.reg src) } :=
    himm ▸ hag'
  exact ⟨m', stepScalar_base m m' s hagree hboard hmod2 hwin4 hmap4 hmap2a hmap2b
    word hread4 hnrvc (iSdDst src imm) hdec hret, hb', hag''⟩

private theorem step_iBgeu {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (offPC : Nat) (hoff : offPC = 0x0c ∨ offPC = 0x44)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced base s.mem)
    (him : ∀ q, Within base.toNat fetchTextBytes q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 offPC) :
    ∃ m', stepScalar.run m = .ok (some iBgeu) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iBgeu) := by
  have hoff4 : offPC + 4 ≤ textBytes := by rcases hoff with rfl | rfl <;> decide
  have hev : offPC % 2 = 0 := by rcases hoff with rfl | rfl <;> decide
  have hread4 : readValue s.mem s.pc 4 = 0x0308f663#32 := by
    rw [hpc]; rcases hoff with rfl | rfl
    · exact (code_readValue_4 hpl hoff4).trans rw_0c
    · exact (code_readValue_4 hpl hoff4).trans rw_44
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega)]
    rcases hoff with rfl | rfl <;> exact nrvc_at _ (by decide)
  have hwin4 : RAMWindow s.pc 4 := hpc ▸ hpl.1.offset (by unfold fetchTextBytes; unfold textBytes at hoff4; omega)
  have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 hev hpl.1 (by unfold fetchTextBytes; unfold textBytes at hoff4; omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by unfold fetchTextBytes; unfold textBytes at hoff4; omega)
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by unfold fetchTextBytes; unfold textBytes at hoff4; omega)
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := fun _ => by
    rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact code_canReadSpan him hpl.1 (by unfold fetchTextBytes; unfold textBytes at hoff4; omega)
  have himm : ((44#13 : BitVec 13).signExtend 64) = 44#64 := by decide
  have himm2 : ((44#13 : BitVec 13).signExtend 64).toNat % 2 = 0 := by decide
  obtain ⟨m', hret, hb', hag'⟩ := retire_branch m s hagree hboard 4 iBgeu
    (decide ((s.reg 16#5).toNat ≤ (s.reg 17#5).toNat)) (s.pc + 44#64) (by
      have hbd := hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 4).pc)
      have hrg := hagree.regs.next (cpuAdvance s 4).pc
      have hexec := run_BTYPE_BGEU (setNextPC m (cpuAdvance s 4).pc) s hrg hbd 17#5 16#5 44#13 himm2 hmod2
      simpa [iBgeu, himm] using hexec)
  refine ⟨m', stepScalar_base m m' s hagree hboard hmod2 hwin4 hmap4 hmap2a hmap2b
    0x0308f663#32 hread4 hnrvc iBgeu (dec_iBgeu m hboard.bare) hret, hb', ?_⟩
  rw [cpuStep_bgeu]
  by_cases hc : (s.reg 16#5).toNat ≤ (s.reg 17#5).toNat
  · simp only [decide_eq_true hc, ↓reduceIte] at hag'
    simp only [hc, ↓reduceIte]; exact hag'
  · simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte] at hag'
    simp only [hc, ↓reduceIte]; exact hag'

private theorem step_iJr {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced base s.mem)
    (him : ∀ q, Within base.toNat fetchTextBytes q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 0x70)
    (hra_even : (s.reg 1#5).toNat % 2 = 0) :
    ∃ m', stepScalar.run m = .ok (some iJr) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iJr) := by
  have hread2 : readValue s.mem s.pc 2 = 0x8082#16 := by
    rw [hpc]; exact (code_readValue_2 hpl (by decide)).trans rh_70
  have hwin2 : RAMWindow s.pc 2 := hpc ▸ hpl.1.offset (by decide)
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun _ =>
    hpc ▸ hpl.1.offset (by decide)
  have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 (by decide) hpl.1 (by decide)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by decide)
  let fall := (cpuAdvance s 2).pc
  let next := setNextPC m fall
  have hexp : (executeSupported iJr).run next =
      .ok (.ExecuteAs (.Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5)))) next := rfl
  have hexec0 := run_JALR_zero next s (hagree.regs.next fall)
    (hboard.of_system (SystemRegistersAgree.setNextPC m fall)) 1#5 0#5 fall (lookup_setNextPC m fall) hra_even
  have hmask : s.reg 1#5 &&& ~~~(1 : Addr) = s.reg 1#5 := mask1_eq_of_even _ hra_even
  have hexec : (executeSupported (.Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5)))).run next =
      .ok (.Retire_Success ())
        (writeGpr (setNextPC next (s.reg 1#5 &&& ~~~(1 : Addr))) 0#5 fall) := by
    rw [hmask]; exact hexec0
  obtain ⟨m', hret, hb', hag'⟩ := retire_jump_expanded m s hagree hboard 2 iJr
    (.Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5)))
    (s.reg 1#5 &&& ~~~(1 : Addr)) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hmod2 hwin2 hwin4 hmap2 hmap4
    0x8082#16 hread2 (by decide) iJr (dec_iJr m hboard.bare) hret, hb', hag'⟩

/-! ## Reusable `RAISE` Block Proof (`eval_raise`) -/

private theorem step_ldSrc_block {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (srcReg dstReg : Reg) (baseOff relOff : Nat) (imm : BitVec 12) (imm64 : Addr) (himm : imm.signExtend 64 = imm64)
    (targetNat : Nat) (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPl : CodePlaced base s.mem) (hIm : ∀ q, Within base.toNat fetchTextBytes q → canRead q 1 = true)
    (hPc : s.pc = base + BitVec.ofNat 64 (baseOff + relOff))
    (hTarg : s.reg srcReg + imm64 = addr targetNat)
    (hFit : Fits targetNat 8) (hAl : targetNat % 8 = 0)
    (hWin : RAMWindow (addr targetNat) 8) (hSpan : canReadSpan canRead (addr targetNat) 8 = true)
    (hCode : (baseOff = 0x00 ∧ srcReg = 11#5) ∨ (baseOff = 0x38 ∧ srcReg = 12#5))
    (hInst : (relOff = 0x04 ∧ dstReg = 16#5 ∧ imm = 0#12) ∨
             (relOff = 0x10 ∧ dstReg = 16#5 ∧ imm = 0#12) ∨
             (relOff = 0x14 ∧ dstReg = 17#5 ∧ imm = 8#12) ∨
             (relOff = 0x20 ∧ dstReg = 16#5 ∧ imm = 16#12) ∨
             (relOff = 0x24 ∧ dstReg = 17#5 ∧ imm = 24#12) ∨
             (relOff = 0x30 ∧ dstReg = 16#5 ∧ imm = 32#12)) :
    ∃ m', stepScalar.run m = .ok (some (iLdSrc srcReg dstReg imm)) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuPut (cpuAdvance s 4) dstReg (read64Mem s.mem (s.reg srcReg + imm64))) := by
  rcases hCode with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hInst with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact step_load_off m s base 0x04 (by decide) (by decide) 0x0005b803#32 rw_04 (by decide) 0#12 imm64 himm 11#5 16#5 targetNat (dec_iLdSrc0_11 m hBoard.bare) hBoard hAgree hPl hIm hPc hTarg hFit hAl hWin hSpan
  · exact step_load_off m s base 0x10 (by decide) (by decide) 0x0005b803#32 rw_10 (by decide) 0#12 imm64 himm 11#5 16#5 targetNat (dec_iLdSrc0_11 m hBoard.bare) hBoard hAgree hPl hIm hPc hTarg hFit hAl hWin hSpan
  · exact step_load_off m s base 0x14 (by decide) (by decide) 0x0085b883#32 rw_14 (by decide) 8#12 imm64 himm 11#5 17#5 targetNat (dec_iLdSrc8_11 m hBoard.bare) hBoard hAgree hPl hIm hPc hTarg hFit hAl hWin hSpan
  · exact step_load_off m s base 0x20 (by decide) (by decide) 0x0105b803#32 rw_20 (by decide) 16#12 imm64 himm 11#5 16#5 targetNat (dec_iLdSrc16_11 m hBoard.bare) hBoard hAgree hPl hIm hPc hTarg hFit hAl hWin hSpan
  · exact step_load_off m s base 0x24 (by decide) (by decide) 0x0185b883#32 rw_24 (by decide) 24#12 imm64 himm 11#5 17#5 targetNat (dec_iLdSrc24_11 m hBoard.bare) hBoard hAgree hPl hIm hPc hTarg hFit hAl hWin hSpan
  · exact step_load_off m s base 0x30 (by decide) (by decide) 0x0205b803#32 rw_30 (by decide) 32#12 imm64 himm 11#5 16#5 targetNat (dec_iLdSrc32_11 m hBoard.bare) hBoard hAgree hPl hIm hPc hTarg hFit hAl hWin hSpan
  · exact step_load_off m s base 0x3c (by decide) (by decide) 0x00063803#32 rw_3c (by decide) 0#12 imm64 himm 12#5 16#5 targetNat (dec_iLdSrc0_12 m hBoard.bare) hBoard hAgree hPl hIm hPc hTarg hFit hAl hWin hSpan
  · exact step_load_off m s base 0x48 (by decide) (by decide) 0x00063803#32 rw_48 (by decide) 0#12 imm64 himm 12#5 16#5 targetNat (dec_iLdSrc0_12 m hBoard.bare) hBoard hAgree hPl hIm hPc hTarg hFit hAl hWin hSpan
  · exact step_load_off m s base 0x4c (by decide) (by decide) 0x00863883#32 rw_4c (by decide) 8#12 imm64 himm 12#5 17#5 targetNat (dec_iLdSrc8_12 m hBoard.bare) hBoard hAgree hPl hIm hPc hTarg hFit hAl hWin hSpan
  · exact step_load_off m s base 0x58 (by decide) (by decide) 0x01063803#32 rw_58 (by decide) 16#12 imm64 himm 12#5 16#5 targetNat (dec_iLdSrc16_12 m hBoard.bare) hBoard hAgree hPl hIm hPc hTarg hFit hAl hWin hSpan
  · exact step_load_off m s base 0x5c (by decide) (by decide) 0x01863883#32 rw_5c (by decide) 24#12 imm64 himm 12#5 17#5 targetNat (dec_iLdSrc24_12 m hBoard.bare) hBoard hAgree hPl hIm hPc hTarg hFit hAl hWin hSpan
  · exact step_load_off m s base 0x68 (by decide) (by decide) 0x02063803#32 rw_68 (by decide) 32#12 imm64 himm 12#5 16#5 targetNat (dec_iLdSrc32_12 m hBoard.bare) hBoard hAgree hPl hIm hPc hTarg hFit hAl hWin hSpan

private theorem step_sdDst_block {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (srcReg : Reg) (baseOff relOff : Nat) (imm : BitVec 12) (imm64 : Addr) (himm : imm.signExtend 64 = imm64)
    (targetNat : Nat) (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPl : CodePlaced base s.mem) (hIm : ∀ q, Within base.toNat fetchTextBytes q → canRead q 1 = true)
    (hPc : s.pc = base + BitVec.ofNat 64 (baseOff + relOff))
    (hTarg : s.reg 13#5 + imm64 = addr targetNat)
    (hFit : Fits targetNat 8) (hAl : targetNat % 8 = 0)
    (hWin : RAMWindow (addr targetNat) 8)
    (hBaseOff : baseOff = 0x00 ∨ baseOff = 0x38)
    (hInst : (relOff = 0x18 ∧ srcReg = 16#5 ∧ imm = 0#12) ∨
             (relOff = 0x1c ∧ srcReg = 17#5 ∧ imm = 8#12) ∨
             (relOff = 0x28 ∧ srcReg = 16#5 ∧ imm = 16#12) ∨
             (relOff = 0x2c ∧ srcReg = 17#5 ∧ imm = 24#12) ∨
             (relOff = 0x34 ∧ srcReg = 16#5 ∧ imm = 32#12)) :
    ∃ m', stepScalar.run m = .ok (some (iSdDst srcReg imm)) m' ∧
      ScalarBoard m' ∧
      StateAgrees canRead m' { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg 13#5 + imm64) (s.reg srcReg) } := by
  rcases hBaseOff with rfl | rfl <;>
    rcases hInst with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact step_store_off m s base 0x18 (by decide) (by decide) 0x0106b023#32 rw_18 (by decide) 0#12 imm64 himm 16#5 targetNat (dec_iSd0 m hBoard.bare) hBoard hAgree hPl hIm hPc hTarg hFit hAl hWin
  · exact step_store_off m s base 0x1c (by decide) (by decide) 0x0116b423#32 rw_1c (by decide) 8#12 imm64 himm 17#5 targetNat (dec_iSd8 m hBoard.bare) hBoard hAgree hPl hIm hPc hTarg hFit hAl hWin
  · exact step_store_off m s base 0x28 (by decide) (by decide) 0x0106b823#32 rw_28 (by decide) 16#12 imm64 himm 16#5 targetNat (dec_iSd16 m hBoard.bare) hBoard hAgree hPl hIm hPc hTarg hFit hAl hWin
  · exact step_store_off m s base 0x2c (by decide) (by decide) 0x0116bc23#32 rw_2c (by decide) 24#12 imm64 himm 17#5 targetNat (dec_iSd24 m hBoard.bare) hBoard hAgree hPl hIm hPc hTarg hFit hAl hWin
  · exact step_store_off m s base 0x34 (by decide) (by decide) 0x0306b023#32 rw_34 (by decide) 32#12 imm64 himm 16#5 targetNat (dec_iSd32 m hBoard.bare) hBoard hAgree hPl hIm hPc hTarg hFit hAl hWin
  · exact step_store_off m s base 0x50 (by decide) (by decide) 0x0106b023#32 rw_50 (by decide) 0#12 imm64 himm 16#5 targetNat (dec_iSd0 m hBoard.bare) hBoard hAgree hPl hIm hPc hTarg hFit hAl hWin
  · exact step_store_off m s base 0x54 (by decide) (by decide) 0x0116b423#32 rw_54 (by decide) 8#12 imm64 himm 17#5 targetNat (dec_iSd8 m hBoard.bare) hBoard hAgree hPl hIm hPc hTarg hFit hAl hWin
  · exact step_store_off m s base 0x60 (by decide) (by decide) 0x0106b823#32 rw_60 (by decide) 16#12 imm64 himm 16#5 targetNat (dec_iSd16 m hBoard.bare) hBoard hAgree hPl hIm hPc hTarg hFit hAl hWin
  · exact step_store_off m s base 0x64 (by decide) (by decide) 0x0116bc23#32 rw_64 (by decide) 24#12 imm64 himm 17#5 targetNat (dec_iSd24 m hBoard.bare) hBoard hAgree hPl hIm hPc hTarg hFit hAl hWin
  · exact step_store_off m s base 0x6c (by decide) (by decide) 0x0306b023#32 rw_6c (by decide) 32#12 imm64 himm 16#5 targetNat (dec_iSd32 m hBoard.bare) hBoard hAgree hPl hIm hPc hTarg hFit hAl hWin

private theorem step_ldDst0_block {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (baseOff : Nat) (hBaseOff : baseOff = 0x00 ∨ baseOff = 0x38)
    (targetNat : Nat) (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPl : CodePlaced base s.mem) (hIm : ∀ q, Within base.toNat fetchTextBytes q → canRead q 1 = true)
    (hPc : s.pc = base + BitVec.ofNat 64 (baseOff + 0x08))
    (hTarg : s.reg 13#5 + 0#64 = addr targetNat)
    (hFit : Fits targetNat 8) (hAl : targetNat % 8 = 0)
    (hWin : RAMWindow (addr targetNat) 8) (hSpan : canReadSpan canRead (addr targetNat) 8 = true) :
    ∃ m', stepScalar.run m = .ok (some iLdDst0) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuPut (cpuAdvance s 4) 17#5 (read64Mem s.mem (s.reg 13#5 + 0#64))) := by
  have hread4 : readValue s.mem s.pc 4 = 0x0006b883#32 := by
    rw [hPc]; rcases hBaseOff with rfl | rfl
    · exact (code_readValue_4 hPl (by decide)).trans rw_08
    · exact (code_readValue_4 hPl (by decide)).trans rw_40
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hPc, code_readValue_2 hPl (by rcases hBaseOff with rfl | rfl <;> decide)]
    rcases hBaseOff with rfl | rfl <;> exact nrvc_at _ (by decide)
  have hwin4 : RAMWindow s.pc 4 := hPc ▸ hPl.1.offset (by rcases hBaseOff with rfl | rfl <;> decide)
  have hmod2 : s.pc.toNat % 2 = 0 := hPc ▸ pc_mod2_zero hPl.2.1 (by rcases hBaseOff with rfl | rfl <;> decide) hPl.1 (by rcases hBaseOff with rfl | rfl <;> decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ =>
    hPc ▸ code_canReadSpan hIm hPl.1 (by rcases hBaseOff with rfl | rfl <;> decide)
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hPc ▸ code_canReadSpan hIm hPl.1 (by rcases hBaseOff with rfl | rfl <;> decide)
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := fun _ => by
    rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact code_canReadSpan hIm hPl.1 (by rcases hBaseOff with rfl | rfl <;> decide)
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  have hea : s.reg 13#5 + (0#12 : BitVec 12).signExtend 64 = addr targetNat := by
    rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, hTarg]
  have hal_a : (s.reg 13#5 + (0#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [hea]; simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by unfold Fits at hFit; omega : targetNat < 2 ^ 64), hAl]
  have hexec : (executeSupported iLdDst0).run next =
      .ok (.Retire_Success ()) (writeGpr next 17#5 (read64Mem s.mem (s.reg 13#5 + (0#12 : BitVec 12).signExtend 64))) := by
    exact execute_LOAD8_RAM next s 13#5 17#5 0#12
      (hBoard.of_system (SystemRegistersAgree.setNextPC m pc'))
      (hAgree.regs.next pc') (hAgree.ram.of_mem_eq rfl) (hea ▸ hWin) hal_a (hea ▸ hSpan)
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_gpr m s hAgree hBoard 4 iLdDst0 17#5 (read64Mem s.mem (s.reg 13#5 + (0#12 : BitVec 12).signExtend 64)) hexec
  exact ⟨m', stepScalar_base m m' s hAgree hBoard hmod2 hwin4 hmap4 hmap2a hmap2b
    0x0006b883#32 hread4 hnrvc iLdDst0 (dec_iLdDst0 m hBoard.bare) hret, hb', by simpa using hag'⟩

private theorem eval_raise (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hImg : HasImage e)
    (hAdm : Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (m0 : SailMachine) (s0 : CPU) (srcReg : Reg) (baseOff dstAddr srcAddr : Nat)
    (hCode : (baseOff = 0x00 ∧ srcReg = 11#5) ∨ (baseOff = 0x38 ∧ srcReg = 12#5))
    (hBoard0 : ScalarBoard m0) (hAgree0 : StateAgrees e.canRead m0 s0)
    (hPl0 : CodePlaced e.base s0.mem)
    (hPc0 : s0.pc = e.base + BitVec.ofNat 64 (baseOff + 0x04))
    (hX13_0 : s0.reg 13#5 = addr dstAddr)
    (hSrc_0 : s0.reg srcReg = addr srcAddr)
    (hDstAl : dstAddr % 8 = 0) (hDstFit : Fits dstAddr 40)
    (hSrcAl : srcAddr % 8 = 0) (hSrcFit : Fits srcAddr 40)
    (hApart : Apart dstAddr 40 srcAddr 40)
    (hCanReadSrc : ∀ p, Within srcAddr 40 p → e.canRead p 1 = true)
    (hCanRW_Dst : ∀ p, Within dstAddr 40 p → e.canRead p 1 = true ∧ e.canWrite p 1 = true)
    (hDstNotImg : ∀ p, Within dstAddr 40 p → ¬Contract.image e p) :
    ∃ mF sF evs,
      (∀ mRest sRest evRest,
        SailWalk e.canRead mF sF mRest sRest evRest →
        SailWalk e.canRead m0 s0 mRest sRest (evs ++ evRest)) ∧
      ScalarBoard mF ∧
      StateAgrees e.canRead mF sF ∧
      sF.pc = e.base + BitVec.ofNat 64 (baseOff + 0x38) ∧
      CodePlaced e.base sF.mem ∧
      (∀ r : Reg, r ≠ 16#5 → r ≠ 17#5 → sF.reg r = s0.reg r) ∧
      (∀ p, ¬Within dstAddr 40 p → sF.mem p = s0.mem p) ∧
      (∀ ev ∈ evs, ev.sp = s0.reg 2#5) ∧
      (if u64At s0.mem dstAddr < u64At s0.mem srcAddr then
        (∀ i < 40, sF.mem (addr (dstAddr + i)) = s0.mem (addr (srcAddr + i))) ∧
        Contract.dataBytes e false evs =
          ((List.range 8).map (fun j => addr srcAddr + BitVec.ofNat 64 j) ++
           (List.range 8).map (fun j => addr dstAddr + BitVec.ofNat 64 j) ++
           (List.range 8).map (fun j => addr srcAddr + BitVec.ofNat 64 j) ++
           (List.range 8).map (fun j => addr (srcAddr + 8) + BitVec.ofNat 64 j) ++
           (List.range 8).map (fun j => addr (srcAddr + 16) + BitVec.ofNat 64 j) ++
           (List.range 8).map (fun j => addr (srcAddr + 24) + BitVec.ofNat 64 j) ++
           (List.range 8).map (fun j => addr (srcAddr + 32) + BitVec.ofNat 64 j)).filter (pubFilter e) ∧
        Contract.dataBytes e true evs =
          ((List.range 8).map (fun j => addr dstAddr + BitVec.ofNat 64 j) ++
           (List.range 8).map (fun j => addr (dstAddr + 8) + BitVec.ofNat 64 j) ++
           (List.range 8).map (fun j => addr (dstAddr + 16) + BitVec.ofNat 64 j) ++
           (List.range 8).map (fun j => addr (dstAddr + 24) + BitVec.ofNat 64 j) ++
           (List.range 8).map (fun j => addr (dstAddr + 32) + BitVec.ofNat 64 j)).filter (pubFilter e) ∧
        Contract.calls e evs = [] ∧
        evs.length = 13
      else
        sF.mem = s0.mem ∧
        Contract.dataBytes e false evs =
          ((List.range 8).map (fun j => addr srcAddr + BitVec.ofNat 64 j) ++
           (List.range 8).map (fun j => addr dstAddr + BitVec.ofNat 64 j)).filter (pubFilter e) ∧
        Contract.dataBytes e true evs = [] ∧
        Contract.calls e evs = [] ∧
        evs.length = 3) := by
  rcases hImg with ⟨hTextProp, _, _, hBoardProp, _, hImProp, _⟩
  have hIm : ∀ q, Within e.base.toNat fetchTextBytes q → e.canRead q 1 = true := hImProp ▸ hAdm.imageRead
  have hRamAll : ∀ q, e.canRead q 1 = true → RAMWindow q 1 := (hBoardProp ▸ hAdm.board).2
  have hBaseOff : baseOff = 0x00 ∨ baseOff = 0x38 := hCode.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  have hSrcNe : srcReg ≠ 0#5 ∧ srcReg ≠ 13#5 ∧ srcReg ≠ 16#5 ∧ srcReg ≠ 17#5 := by
    rcases hCode with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact ⟨by decide, by decide, by decide, by decide⟩
  have hDstFit0  : Fits dstAddr 8        := by unfold Fits at hDstFit ⊢; omega
  have hDstFit8  : Fits (dstAddr + 8) 8  := by unfold Fits at hDstFit ⊢; omega
  have hDstFit16 : Fits (dstAddr + 16) 8 := by unfold Fits at hDstFit ⊢; omega
  have hDstFit24 : Fits (dstAddr + 24) 8 := by unfold Fits at hDstFit ⊢; omega
  have hDstFit32 : Fits (dstAddr + 32) 8 := by unfold Fits at hDstFit ⊢; omega
  have hSrcFit0  : Fits srcAddr 8        := by unfold Fits at hSrcFit ⊢; omega
  have hSrcFit8  : Fits (srcAddr + 8) 8  := by unfold Fits at hSrcFit ⊢; omega
  have hSrcFit16 : Fits (srcAddr + 16) 8 := by unfold Fits at hSrcFit ⊢; omega
  have hSrcFit24 : Fits (srcAddr + 24) 8 := by unfold Fits at hSrcFit ⊢; omega
  have hSrcFit32 : Fits (srcAddr + 32) 8 := by unfold Fits at hSrcFit ⊢; omega
  have hDstAl8  : (dstAddr + 8) % 8 = 0  := by omega
  have hDstAl16 : (dstAddr + 16) % 8 = 0 := by omega
  have hDstAl24 : (dstAddr + 24) % 8 = 0 := by omega
  have hDstAl32 : (dstAddr + 32) % 8 = 0 := by omega
  have hSrcAl8  : (srcAddr + 8) % 8 = 0  := by omega
  have hSrcAl16 : (srcAddr + 16) % 8 = 0 := by omega
  have hSrcAl24 : (srcAddr + 24) % 8 = 0 := by omega
  have hSrcAl32 : (srcAddr + 32) % 8 = 0 := by omega
  have mkSrcSpan : ∀ off, off + 8 ≤ 40 → Fits (srcAddr + off) 8 →
      canReadSpan e.canRead (addr (srcAddr + off)) 8 = true ∧ RAMWindow (addr (srcAddr + off)) 8 := by
    intro off ho hf
    have hsp : canReadSpan e.canRead (addr (srcAddr + off)) 8 = true := by
      apply canReadSpan_of_all
      intro j hj
      rw [addr_add_nat (srcAddr + off) j (by unfold Fits at hf; omega)]
      have hlt : srcAddr + off + j < 2 ^ 64 := by unfold Fits at hf; omega
      exact hCanReadSrc _ ⟨by unfold addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega,
        by unfold addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega⟩
    have hwin := ramWindow_8_of_pointwise hRamAll (srcAddr + off) hf (fun j hj => by
      rw [addr_add_nat (srcAddr + off) j (by unfold Fits at hf; omega)]
      have hlt : srcAddr + off + j < 2 ^ 64 := by unfold Fits at hf; omega
      exact hCanReadSrc _ ⟨by unfold addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega,
        by unfold addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega⟩)
    exact ⟨hsp, hwin⟩
  have mkDstSpan : ∀ off, off + 8 ≤ 40 → Fits (dstAddr + off) 8 →
      canReadSpan e.canRead (addr (dstAddr + off)) 8 = true ∧ RAMWindow (addr (dstAddr + off)) 8 := by
    intro off ho hf
    have hsp : canReadSpan e.canRead (addr (dstAddr + off)) 8 = true := by
      apply canReadSpan_of_all
      intro j hj
      rw [addr_add_nat (dstAddr + off) j (by unfold Fits at hf; omega)]
      have hlt : dstAddr + off + j < 2 ^ 64 := by unfold Fits at hf; omega
      exact (hCanRW_Dst _ ⟨by unfold addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega,
        by unfold addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega⟩).1
    have hwin := ramWindow_8_of_pointwise hRamAll (dstAddr + off) hf (fun j hj => by
      rw [addr_add_nat (dstAddr + off) j (by unfold Fits at hf; omega)]
      have hlt : dstAddr + off + j < 2 ^ 64 := by unfold Fits at hf; omega
      exact (hCanRW_Dst _ ⟨by unfold addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega,
        by unfold addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega⟩).1)
    exact ⟨hsp, hwin⟩
  obtain ⟨hSpanSrc0, hWinSrc0⟩ := mkSrcSpan 0 (by omega) hSrcFit0
  obtain ⟨hSpanSrc8, hWinSrc8⟩ := mkSrcSpan 8 (by omega) hSrcFit8
  obtain ⟨hSpanSrc16, hWinSrc16⟩ := mkSrcSpan 16 (by omega) hSrcFit16
  obtain ⟨hSpanSrc24, hWinSrc24⟩ := mkSrcSpan 24 (by omega) hSrcFit24
  obtain ⟨hSpanSrc32, hWinSrc32⟩ := mkSrcSpan 32 (by omega) hSrcFit32
  obtain ⟨hSpanDst0, hWinDst0⟩ := mkDstSpan 0 (by omega) hDstFit0
  obtain ⟨hSpanDst8, hWinDst8⟩ := mkDstSpan 8 (by omega) hDstFit8
  obtain ⟨hSpanDst16, hWinDst16⟩ := mkDstSpan 16 (by omega) hDstFit16
  obtain ⟨hSpanDst24, hWinDst24⟩ := mkDstSpan 24 (by omega) hDstFit24
  obtain ⟨hSpanDst32, hWinDst32⟩ := mkDstSpan 32 (by omega) hDstFit32

  let v0 := read64Mem s0.mem (addr srcAddr)
  let v1 := read64Mem s0.mem (addr (srcAddr + 8))
  let v2 := read64Mem s0.mem (addr (srcAddr + 16))
  let v3 := read64Mem s0.mem (addr (srcAddr + 24))
  let v4 := read64Mem s0.mem (addr (srcAddr + 32))
  let oldEpoch := read64Mem s0.mem (addr dstAddr)

  -- Step 0: ld a6, 0(srcReg)
  let ev0 : Event := ⟨s0.pc, s0.reg 2#5, dataAccessesAt s0 (iLdSrc srcReg 16#5 0#12), none⟩
  have hdat0 : ev0.accesses = [⟨false, addr srcAddr, 8⟩] := by
    simp [ev0, dataAccessesAt, show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, hSrc_0, BitVec.add_zero]
  obtain ⟨m1, hs0, hb1, hv1⟩ := step_ldSrc_block m0 s0 e.base srcReg 16#5 baseOff 0x04 0#12 0#64 rfl srcAddr
    hBoard0 hAgree0 hPl0 hIm hPc0 (by rw [hSrc_0, BitVec.add_zero]) hSrcFit0 hSrcAl hWinSrc0 hSpanSrc0 hCode (Or.inl ⟨rfl, rfl, rfl⟩)
  obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = cpuStep s0 (iLdSrc srcReg 16#5 0#12) := ⟨_, rfl⟩
  have hs1_eq : s1 = cpuPut (cpuAdvance s0 4) 16#5 v0 := by
    rw [hs1_def, cpuStep_ldSrc, show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, hSrc_0, BitVec.add_zero]
  rw [hSrc_0, BitVec.add_zero] at hv1; rw [← hs1_eq] at hv1
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (baseOff + 0x08) := by
    rw [hs1_eq, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hPc0, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs1_mem : s1.mem = s0.mem := by rw [hs1_eq, cpuPut_mem, cpuAdvance_mem]
  have hs1_pl : CodePlaced e.base s1.mem := by rw [hs1_mem]; exact hPl0
  have hs1_16 : s1.reg 16#5 = v0 := by rw [hs1_eq, cpuPut_reg_eq _ (by decide)]
  have hs1_13 : s1.reg 13#5 = addr dstAddr := by rw [hs1_eq, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hX13_0
  have hs1_src : s1.reg srcReg = addr srcAddr := by rw [hs1_eq, cpuPut_reg_ne _ hSrcNe.1 hSrcNe.2.2.1, cpuAdvance_reg]; exact hSrc_0
  have hs1_2 : s1.reg 2#5 = s0.reg 2#5 := by rw [hs1_eq, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]
  have hs1_reg : ∀ r : Reg, r ≠ 16#5 → s1.reg r = s0.reg r := fun r hr => by
    by_cases h0 : r = 0#5
    · subst h0; rfl
    · rw [hs1_eq, cpuPut_reg_ne _ h0 hr, cpuAdvance_reg]

  -- Step 1: ld a7, 0(a3)
  let ev1 : Event := ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 iLdDst0, none⟩
  have hdat1 : ev1.accesses = [⟨false, addr dstAddr, 8⟩] := by
    simp [ev1, dataAccessesAt, show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, hs1_13, BitVec.add_zero]
  obtain ⟨m2, hs1, hb2, hv2⟩ := step_ldDst0_block m1 s1 e.base baseOff hBaseOff dstAddr
    hb1 hv1 hs1_pl hIm hs1_pc (by rw [hs1_13, BitVec.add_zero]) hDstFit0 hDstAl hWinDst0 hSpanDst0
  obtain ⟨s2, hs2_def⟩ : ∃ s2, s2 = cpuStep s1 iLdDst0 := ⟨_, rfl⟩
  have hs2_eq : s2 = cpuPut (cpuAdvance s1 4) 17#5 oldEpoch := by
    rw [hs2_def, cpuStep_ldDst0, hs1_13, BitVec.add_zero, hs1_mem]
  rw [hs1_13, BitVec.add_zero, hs1_mem] at hv2; rw [← hs2_eq] at hv2
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (baseOff + 0x0c) := by
    rw [hs2_eq, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs1_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs2_mem : s2.mem = s0.mem := by rw [hs2_eq, cpuPut_mem, cpuAdvance_mem, hs1_mem]
  have hs2_pl : CodePlaced e.base s2.mem := by rw [hs2_mem]; exact hPl0
  have hs2_16 : s2.reg 16#5 = v0 := by rw [hs2_eq, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_16]
  have hs2_17 : s2.reg 17#5 = oldEpoch := by rw [hs2_eq, cpuPut_reg_eq _ (by decide)]
  have hs2_13 : s2.reg 13#5 = addr dstAddr := by rw [hs2_eq, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_13]
  have hs2_src : s2.reg srcReg = addr srcAddr := by rw [hs2_eq, cpuPut_reg_ne _ hSrcNe.1 hSrcNe.2.2.2, cpuAdvance_reg, hs1_src]
  have hs2_2 : s2.reg 2#5 = s0.reg 2#5 := by rw [hs2_eq, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_2]
  have hs2_reg : ∀ r : Reg, r ≠ 16#5 → r ≠ 17#5 → s2.reg r = s0.reg r := fun r hr16 hr17 => by
    by_cases h0 : r = 0#5
    · subst h0; rfl
    · rw [hs2_eq, cpuPut_reg_ne _ h0 hr17, cpuAdvance_reg, hs1_reg r hr16]

  -- Step 2: bgeu a7, a6, +44
  let ev2 : Event := ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 iBgeu, none⟩
  have hdat2 : ev2.accesses = [] := rfl
  have hbge_off : (baseOff + 0x0c = 0x0c) ∨ (baseOff + 0x0c = 0x44) := by
    rcases hBaseOff with rfl | rfl <;> decide
  obtain ⟨m3, hs2, hb3, hv3⟩ := step_iBgeu m2 s2 e.base (baseOff + 0x0c) hbge_off hb2 hv2 hs2_pl hIm hs2_pc
  obtain ⟨s3, hs3_def⟩ : ∃ s3, s3 = cpuStep s2 iBgeu := ⟨_, rfl⟩
  rw [← hs3_def] at hv3
  have hv0_nat : (s2.reg 16#5).toNat = u64At s0.mem srcAddr := by
    rw [hs2_16]; exact read64Mem_eq_u64At s0.mem srcAddr hSrcFit0
  have hold_nat : (s2.reg 17#5).toNat = u64At s0.mem dstAddr := by
    rw [hs2_17]; exact read64Mem_eq_u64At s0.mem dstAddr hDstFit0

  by_cases hlt : u64At s0.mem dstAddr < u64At s0.mem srcAddr
  · -- Branch NOT taken: copy 40 bytes (10 instructions: ld,ld,sd,sd,ld,ld,sd,sd,ld,sd)
    have hntk : ¬((s2.reg 16#5).toNat ≤ (s2.reg 17#5).toNat) := by rw [hv0_nat, hold_nat]; omega
    have hs3_eq : s3 = cpuAdvance s2 4 := by rw [hs3_def, cpuStep_bgeu, ite_eq_right hntk]
    have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (baseOff + 0x10) := by
      rw [hs3_eq]; dsimp only [cpuAdvance]; rw [hs2_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hs3_mem : s3.mem = s0.mem := by rw [hs3_eq, cpuAdvance_mem, hs2_mem]
    have hs3_pl : CodePlaced e.base s3.mem := by rw [hs3_mem]; exact hPl0
    have hs3_13 : s3.reg 13#5 = addr dstAddr := by rw [hs3_eq, cpuAdvance_reg, hs2_13]
    have hs3_src : s3.reg srcReg = addr srcAddr := by rw [hs3_eq, cpuAdvance_reg, hs2_src]
    have hs3_2 : s3.reg 2#5 = s0.reg 2#5 := by rw [hs3_eq, cpuAdvance_reg, hs2_2]
    have hs3_reg : ∀ r : Reg, r ≠ 16#5 → r ≠ 17#5 → s3.reg r = s0.reg r := fun r h16 h17 => by
      rw [hs3_eq, cpuAdvance_reg]; exact hs2_reg r h16 h17

    -- Step 3: ld a6, 0(srcReg)
    let ev3 : Event := ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 (iLdSrc srcReg 16#5 0#12), none⟩
    have hdat3 : ev3.accesses = [⟨false, addr srcAddr, 8⟩] := by
      simp [ev3, dataAccessesAt, show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, hs3_src, BitVec.add_zero]
    obtain ⟨m4, hs3, hb4, hv4⟩ := step_ldSrc_block m3 s3 e.base srcReg 16#5 baseOff 0x10 0#12 0#64 rfl srcAddr
      hb3 hv3 hs3_pl hIm hs3_pc (by rw [hs3_src, BitVec.add_zero]) hSrcFit0 hSrcAl hWinSrc0 hSpanSrc0 hCode (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
    obtain ⟨s4, hs4_def⟩ : ∃ s4, s4 = cpuStep s3 (iLdSrc srcReg 16#5 0#12) := ⟨_, rfl⟩
    have hs4_eq : s4 = cpuPut (cpuAdvance s3 4) 16#5 v0 := by
      rw [hs4_def, cpuStep_ldSrc, show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, hs3_src, BitVec.add_zero, hs3_mem]
    rw [hs3_src, BitVec.add_zero, hs3_mem] at hv4; rw [← hs4_eq] at hv4
    have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (baseOff + 0x14) := by
      rw [hs4_eq, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs3_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hs4_mem : s4.mem = s0.mem := by rw [hs4_eq, cpuPut_mem, cpuAdvance_mem, hs3_mem]
    have hs4_pl : CodePlaced e.base s4.mem := by rw [hs4_mem]; exact hPl0
    have hs4_16 : s4.reg 16#5 = v0 := by rw [hs4_eq, cpuPut_reg_eq _ (by decide)]
    have hs4_13 : s4.reg 13#5 = addr dstAddr := by rw [hs4_eq, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs3_13]
    have hs4_src : s4.reg srcReg = addr srcAddr := by rw [hs4_eq, cpuPut_reg_ne _ hSrcNe.1 hSrcNe.2.2.1, cpuAdvance_reg, hs3_src]
    have hs4_2 : s4.reg 2#5 = s0.reg 2#5 := by rw [hs4_eq, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs3_2]
    have hs4_reg : ∀ r : Reg, r ≠ 16#5 → r ≠ 17#5 → s4.reg r = s0.reg r := fun r h16 h17 => by
      by_cases h0 : r = 0#5
      · subst h0; rfl
      · rw [hs4_eq, cpuPut_reg_ne _ h0 h16, cpuAdvance_reg]; exact hs3_reg r h16 h17

    -- Step 4: ld a7, 8(srcReg)
    let ev4 : Event := ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 (iLdSrc srcReg 17#5 8#12), none⟩
    have hAddSrc8 : addr srcAddr + 8#64 = addr (srcAddr + 8) := addr_add_nat srcAddr 8 (by unfold Fits at hSrcFit; omega)
    have hdat4 : ev4.accesses = [⟨false, addr (srcAddr + 8), 8⟩] := by
      simp [ev4, dataAccessesAt, show (8#12 : BitVec 12).signExtend 64 = 8#64 from rfl, hs4_src, hAddSrc8]
    obtain ⟨m5, hs4, hb5, hv5⟩ := step_ldSrc_block m4 s4 e.base srcReg 17#5 baseOff 0x14 8#12 8#64 rfl (srcAddr + 8)
      hb4 hv4 hs4_pl hIm hs4_pc (by rw [hs4_src, hAddSrc8]) hSrcFit8 hSrcAl8 hWinSrc8 hSpanSrc8 hCode (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
    obtain ⟨s5, hs5_def⟩ : ∃ s5, s5 = cpuStep s4 (iLdSrc srcReg 17#5 8#12) := ⟨_, rfl⟩
    have hs5_eq : s5 = cpuPut (cpuAdvance s4 4) 17#5 v1 := by
      rw [hs5_def, cpuStep_ldSrc, show (8#12 : BitVec 12).signExtend 64 = 8#64 from rfl, hs4_src, hAddSrc8, hs4_mem]
    rw [hs4_src, hAddSrc8, hs4_mem] at hv5; rw [← hs5_eq] at hv5
    have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (baseOff + 0x18) := by
      rw [hs5_eq, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs4_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hs5_mem : s5.mem = s0.mem := by rw [hs5_eq, cpuPut_mem, cpuAdvance_mem, hs4_mem]
    have hs5_pl : CodePlaced e.base s5.mem := by rw [hs5_mem]; exact hPl0
    have hs5_16 : s5.reg 16#5 = v0 := by rw [hs5_eq, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs4_16]
    have hs5_17 : s5.reg 17#5 = v1 := by rw [hs5_eq, cpuPut_reg_eq _ (by decide)]
    have hs5_13 : s5.reg 13#5 = addr dstAddr := by rw [hs5_eq, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs4_13]
    have hs5_src : s5.reg srcReg = addr srcAddr := by rw [hs5_eq, cpuPut_reg_ne _ hSrcNe.1 hSrcNe.2.2.2, cpuAdvance_reg, hs4_src]
    have hs5_2 : s5.reg 2#5 = s0.reg 2#5 := by rw [hs5_eq, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs4_2]
    have hs5_reg : ∀ r : Reg, r ≠ 16#5 → r ≠ 17#5 → s5.reg r = s0.reg r := fun r h16 h17 => by
      by_cases h0 : r = 0#5
      · subst h0; rfl
      · rw [hs5_eq, cpuPut_reg_ne _ h0 h17, cpuAdvance_reg]; exact hs4_reg r h16 h17

    -- Step 5: sd a6, 0(a3)
    let ev5 : Event := ⟨s5.pc, s5.reg 2#5, dataAccessesAt s5 (iSdDst 16#5 0#12), none⟩
    have hdat5 : ev5.accesses = [⟨true, addr dstAddr, 8⟩] := by
      simp [ev5, dataAccessesAt, show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, hs5_13, BitVec.add_zero]
    obtain ⟨m6, hs5, hb6, hv6⟩ := step_sdDst_block m5 s5 e.base 16#5 baseOff 0x18 0#12 0#64 rfl dstAddr
      hb5 hv5 hs5_pl hIm hs5_pc (by rw [hs5_13, BitVec.add_zero]) hDstFit0 hDstAl hWinDst0 hBaseOff (Or.inl ⟨rfl, rfl, rfl⟩)
    obtain ⟨s6, hs6_def⟩ : ∃ s6, s6 = cpuStep s5 (iSdDst 16#5 0#12) := ⟨_, rfl⟩
    have hs6_eq : s6 = { cpuAdvance s5 4 with mem := store64Mem s0.mem (addr dstAddr) v0 } := by
      rw [hs6_def, cpuStep_sdDst, show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, hs5_13, BitVec.add_zero, hs5_16, hs5_mem]
    rw [hs5_13, BitVec.add_zero, hs5_16, hs5_mem] at hv6; rw [← hs6_eq] at hv6
    have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (baseOff + 0x1c) := by
      rw [hs6_eq]; dsimp only [cpuAdvance]; rw [hs5_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    let mem1a := store64Mem s0.mem (addr dstAddr) v0
    have hs6_mem : s6.mem = mem1a := by rw [hs6_eq]
    have hPl_write : ∀ (mem : Lantern.Reference.Memory),
        (∀ i < textBytes, mem (e.base + BitVec.ofNat 64 i) = linkedByte i) → CodePlaced e.base mem :=
      fun mem h => ⟨hPl0.1, hPl0.2.1, h⟩
    have hCodeNotDst : ∀ (wBase : Nat), Fits wBase 8 → (∀ p, Within wBase 8 p → Within dstAddr 40 p) →
        ∀ i < textBytes, ¬Within wBase 8 (e.base + BitVec.ofNat 64 i) := by
      intro wBase _ hw i hi hw2
      apply hDstNotImg _ (hw _ hw2)
      unfold Contract.image
      have hno := hPl0.1.noWrap
      have hi64 : i < 2 ^ 64 := by unfold textBytes at hi; omega
      have hsum : e.base.toNat + i < 2 ^ 64 := by unfold fetchTextBytes at hno; unfold textBytes at hi; omega
      have hnat : (e.base + BitVec.ofNat 64 i).toNat = e.base.toNat + i := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi64, Nat.mod_eq_of_lt hsum]
      rw [hTextProp]; unfold Within; rw [hnat]; unfold textBytes at hi ⊢; omega
    have hs6_pl : CodePlaced e.base s6.mem := by
      rw [hs6_mem]; apply hPl_write; intro i hi; dsimp only [mem1a]
      rw [store64Mem_outside _ dstAddr _ hDstFit0 _ (hCodeNotDst dstAddr hDstFit0 (fun _ h => ⟨by unfold Within at h; omega, by unfold Within at h; omega⟩) i hi)]
      exact hPl0.2.2 i hi
    have hs6_17 : s6.reg 17#5 = v1 := by rw [hs6_eq]; exact hs5_17
    have hs6_13 : s6.reg 13#5 = addr dstAddr := by rw [hs6_eq]; exact hs5_13
    have hs6_src : s6.reg srcReg = addr srcAddr := by rw [hs6_eq]; exact hs5_src
    have hs6_2 : s6.reg 2#5 = s0.reg 2#5 := by rw [hs6_eq]; exact hs5_2
    have hs6_reg : ∀ r : Reg, r ≠ 16#5 → r ≠ 17#5 → s6.reg r = s0.reg r := fun r h16 h17 => by
      rw [hs6_eq]; exact hs5_reg r h16 h17

    -- Step 6: sd a7, 8(a3)
    let ev6 : Event := ⟨s6.pc, s6.reg 2#5, dataAccessesAt s6 (iSdDst 17#5 8#12), none⟩
    have hAddDst8 : addr dstAddr + 8#64 = addr (dstAddr + 8) := addr_add_nat dstAddr 8 (by unfold Fits at hDstFit; omega)
    have hdat6 : ev6.accesses = [⟨true, addr (dstAddr + 8), 8⟩] := by
      simp [ev6, dataAccessesAt, show (8#12 : BitVec 12).signExtend 64 = 8#64 from rfl, hs6_13, hAddDst8]
    obtain ⟨m7, hs6, hb7, hv7⟩ := step_sdDst_block m6 s6 e.base 17#5 baseOff 0x1c 8#12 8#64 rfl (dstAddr + 8)
      hb6 hv6 hs6_pl hIm hs6_pc (by rw [hs6_13, hAddDst8]) hDstFit8 hDstAl8 hWinDst8 hBaseOff (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
    obtain ⟨s7, hs7_def⟩ : ∃ s7, s7 = cpuStep s6 (iSdDst 17#5 8#12) := ⟨_, rfl⟩
    let mem1 := store64Mem mem1a (addr (dstAddr + 8)) v1
    have hs7_eq : s7 = { cpuAdvance s6 4 with mem := mem1 } := by
      rw [hs7_def, cpuStep_sdDst, show (8#12 : BitVec 12).signExtend 64 = 8#64 from rfl, hs6_13, hAddDst8, hs6_17, hs6_mem]
    rw [hs6_13, hAddDst8, hs6_17, hs6_mem] at hv7; rw [← hs7_eq] at hv7
    have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 (baseOff + 0x20) := by
      rw [hs7_eq]; dsimp only [cpuAdvance]; rw [hs6_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hs7_mem : s7.mem = mem1 := by rw [hs7_eq]
    have hs7_pl : CodePlaced e.base s7.mem := by
      rw [hs7_mem]; apply hPl_write; intro i hi; dsimp only [mem1]
      rw [store64Mem_outside _ (dstAddr + 8) _ hDstFit8 _ (hCodeNotDst (dstAddr + 8) hDstFit8 (fun _ h => ⟨by unfold Within at h; omega, by unfold Within at h; omega⟩) i hi)]
      rw [← hs6_mem]; exact hs6_pl.2.2 i hi
    have hs7_13 : s7.reg 13#5 = addr dstAddr := by rw [hs7_eq]; exact hs6_13
    have hs7_src : s7.reg srcReg = addr srcAddr := by rw [hs7_eq]; exact hs6_src
    have hs7_2 : s7.reg 2#5 = s0.reg 2#5 := by rw [hs7_eq]; exact hs6_2
    have hs7_reg : ∀ r : Reg, r ≠ 16#5 → r ≠ 17#5 → s7.reg r = s0.reg r := fun r h16 h17 => by
      rw [hs7_eq]; exact hs6_reg r h16 h17

    have hmem1_src : ∀ j, j < 40 → mem1 (addr (srcAddr + j)) = s0.mem (addr (srcAddr + j)) := by
      intro j hj
      have hnw : ¬Within dstAddr 40 (addr (srcAddr + j)) := by
        have hlt : srcAddr + j < 2 ^ 64 := by unfold Fits at hSrcFit; omega
        unfold Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
        unfold Apart at hApart; omega
      have hnw0 : ¬Within dstAddr 8 (addr (srcAddr + j)) := fun h => hnw ⟨by unfold Within at h; omega, by unfold Within at h; omega⟩
      have hnw8 : ¬Within (dstAddr + 8) 8 (addr (srcAddr + j)) := fun h => hnw ⟨by unfold Within at h; omega, by unfold Within at h; omega⟩
      dsimp only [mem1, mem1a]
      rw [store64Mem_outside _ (dstAddr + 8) v1 hDstFit8 _ hnw8, store64Mem_outside _ dstAddr v0 hDstFit0 _ hnw0]

    -- Step 7: ld a6, 16(srcReg)
    let ev7 : Event := ⟨s7.pc, s7.reg 2#5, dataAccessesAt s7 (iLdSrc srcReg 16#5 16#12), none⟩
    have hAddSrc16 : addr srcAddr + 16#64 = addr (srcAddr + 16) := addr_add_nat srcAddr 16 (by unfold Fits at hSrcFit; omega)
    have hdat7 : ev7.accesses = [⟨false, addr (srcAddr + 16), 8⟩] := by
      simp [ev7, dataAccessesAt, show (16#12 : BitVec 12).signExtend 64 = 16#64 from rfl, hs7_src, hAddSrc16]
    obtain ⟨m8, hs7, hb8, hv8⟩ := step_ldSrc_block m7 s7 e.base srcReg 16#5 baseOff 0x20 16#12 16#64 rfl (srcAddr + 16)
      hb7 hv7 hs7_pl hIm hs7_pc (by rw [hs7_src, hAddSrc16]) hSrcFit16 hSrcAl16 hWinSrc16 hSpanSrc16 hCode (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))
    obtain ⟨s8, hs8_def⟩ : ∃ s8, s8 = cpuStep s7 (iLdSrc srcReg 16#5 16#12) := ⟨_, rfl⟩
    have hs8_v2 : read64Mem mem1 (addr (srcAddr + 16)) = v2 :=
      read64Mem_congr mem1 s0.mem (srcAddr + 16) hSrcFit16 fun j hj => by
        rw [show srcAddr + 16 + j = srcAddr + (16 + j) by omega]; exact hmem1_src (16 + j) (by omega)
    have hs8_eq : s8 = cpuPut (cpuAdvance s7 4) 16#5 v2 := by
      rw [hs8_def, cpuStep_ldSrc, show (16#12 : BitVec 12).signExtend 64 = 16#64 from rfl, hs7_src, hAddSrc16, hs7_mem, hs8_v2]
    rw [hs7_src, hAddSrc16, hs7_mem, hs8_v2] at hv8; rw [← hs8_eq] at hv8
    have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 (baseOff + 0x24) := by
      rw [hs8_eq, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs7_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hs8_mem : s8.mem = mem1 := by rw [hs8_eq, cpuPut_mem, cpuAdvance_mem, hs7_mem]
    have hs8_pl : CodePlaced e.base s8.mem := by rw [hs8_mem, ← hs7_mem]; exact hs7_pl
    have hs8_16 : s8.reg 16#5 = v2 := by rw [hs8_eq, cpuPut_reg_eq _ (by decide)]
    have hs8_13 : s8.reg 13#5 = addr dstAddr := by rw [hs8_eq, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs7_13]
    have hs8_src : s8.reg srcReg = addr srcAddr := by rw [hs8_eq, cpuPut_reg_ne _ hSrcNe.1 hSrcNe.2.2.1, cpuAdvance_reg, hs7_src]
    have hs8_2 : s8.reg 2#5 = s0.reg 2#5 := by rw [hs8_eq, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs7_2]
    have hs8_reg : ∀ r : Reg, r ≠ 16#5 → r ≠ 17#5 → s8.reg r = s0.reg r := fun r h16 h17 => by
      by_cases h0 : r = 0#5
      · subst h0; rfl
      · rw [hs8_eq, cpuPut_reg_ne _ h0 h16, cpuAdvance_reg]; exact hs7_reg r h16 h17

    -- Step 8: ld a7, 24(srcReg)
    let ev8 : Event := ⟨s8.pc, s8.reg 2#5, dataAccessesAt s8 (iLdSrc srcReg 17#5 24#12), none⟩
    have hAddSrc24 : addr srcAddr + 24#64 = addr (srcAddr + 24) := addr_add_nat srcAddr 24 (by unfold Fits at hSrcFit; omega)
    have hdat8 : ev8.accesses = [⟨false, addr (srcAddr + 24), 8⟩] := by
      simp [ev8, dataAccessesAt, show (24#12 : BitVec 12).signExtend 64 = 24#64 from rfl, hs8_src, hAddSrc24]
    obtain ⟨m9, hs8, hb9, hv9⟩ := step_ldSrc_block m8 s8 e.base srcReg 17#5 baseOff 0x24 24#12 24#64 rfl (srcAddr + 24)
      hb8 hv8 hs8_pl hIm hs8_pc (by rw [hs8_src, hAddSrc24]) hSrcFit24 hSrcAl24 hWinSrc24 hSpanSrc24 hCode (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))
    obtain ⟨s9, hs9_def⟩ : ∃ s9, s9 = cpuStep s8 (iLdSrc srcReg 17#5 24#12) := ⟨_, rfl⟩
    have hs9_v3 : read64Mem mem1 (addr (srcAddr + 24)) = v3 :=
      read64Mem_congr mem1 s0.mem (srcAddr + 24) hSrcFit24 fun j hj => by
        rw [show srcAddr + 24 + j = srcAddr + (24 + j) by omega]; exact hmem1_src (24 + j) (by omega)
    have hs9_eq : s9 = cpuPut (cpuAdvance s8 4) 17#5 v3 := by
      rw [hs9_def, cpuStep_ldSrc, show (24#12 : BitVec 12).signExtend 64 = 24#64 from rfl, hs8_src, hAddSrc24, hs8_mem, hs9_v3]
    rw [hs8_src, hAddSrc24, hs8_mem, hs9_v3] at hv9; rw [← hs9_eq] at hv9
    have hs9_pc : s9.pc = e.base + BitVec.ofNat 64 (baseOff + 0x28) := by
      rw [hs9_eq, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs8_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hs9_mem : s9.mem = mem1 := by rw [hs9_eq, cpuPut_mem, cpuAdvance_mem, hs8_mem]
    have hs9_pl : CodePlaced e.base s9.mem := by rw [hs9_mem, ← hs8_mem]; exact hs8_pl
    have hs9_16 : s9.reg 16#5 = v2 := by rw [hs9_eq, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs8_16]
    have hs9_17 : s9.reg 17#5 = v3 := by rw [hs9_eq, cpuPut_reg_eq _ (by decide)]
    have hs9_13 : s9.reg 13#5 = addr dstAddr := by rw [hs9_eq, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs8_13]
    have hs9_src : s9.reg srcReg = addr srcAddr := by rw [hs9_eq, cpuPut_reg_ne _ hSrcNe.1 hSrcNe.2.2.2, cpuAdvance_reg, hs8_src]
    have hs9_2 : s9.reg 2#5 = s0.reg 2#5 := by rw [hs9_eq, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs8_2]
    have hs9_reg : ∀ r : Reg, r ≠ 16#5 → r ≠ 17#5 → s9.reg r = s0.reg r := fun r h16 h17 => by
      by_cases h0 : r = 0#5
      · subst h0; rfl
      · rw [hs9_eq, cpuPut_reg_ne _ h0 h17, cpuAdvance_reg]; exact hs8_reg r h16 h17

    -- Step 9: sd a6, 16(a3)
    let ev9 : Event := ⟨s9.pc, s9.reg 2#5, dataAccessesAt s9 (iSdDst 16#5 16#12), none⟩
    have hAddDst16 : addr dstAddr + 16#64 = addr (dstAddr + 16) := addr_add_nat dstAddr 16 (by unfold Fits at hDstFit; omega)
    have hdat9 : ev9.accesses = [⟨true, addr (dstAddr + 16), 8⟩] := by
      simp [ev9, dataAccessesAt, show (16#12 : BitVec 12).signExtend 64 = 16#64 from rfl, hs9_13, hAddDst16]
    obtain ⟨m10, hs9, hb10, hv10⟩ := step_sdDst_block m9 s9 e.base 16#5 baseOff 0x28 16#12 16#64 rfl (dstAddr + 16)
      hb9 hv9 hs9_pl hIm hs9_pc (by rw [hs9_13, hAddDst16]) hDstFit16 hDstAl16 hWinDst16 hBaseOff (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
    obtain ⟨s10, hs10_def⟩ : ∃ s10, s10 = cpuStep s9 (iSdDst 16#5 16#12) := ⟨_, rfl⟩
    let mem2a := store64Mem mem1 (addr (dstAddr + 16)) v2
    have hs10_eq : s10 = { cpuAdvance s9 4 with mem := mem2a } := by
      rw [hs10_def, cpuStep_sdDst, show (16#12 : BitVec 12).signExtend 64 = 16#64 from rfl, hs9_13, hAddDst16, hs9_16, hs9_mem]
    rw [hs9_13, hAddDst16, hs9_16, hs9_mem] at hv10; rw [← hs10_eq] at hv10
    have hs10_pc : s10.pc = e.base + BitVec.ofNat 64 (baseOff + 0x2c) := by
      rw [hs10_eq]; dsimp only [cpuAdvance]; rw [hs9_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hs10_mem : s10.mem = mem2a := by rw [hs10_eq]
    have hs10_pl : CodePlaced e.base s10.mem := by
      rw [hs10_mem]; apply hPl_write; intro i hi; dsimp only [mem2a]
      rw [store64Mem_outside _ (dstAddr + 16) _ hDstFit16 _ (hCodeNotDst (dstAddr + 16) hDstFit16 (fun _ h => ⟨by unfold Within at h; omega, by unfold Within at h; omega⟩) i hi)]
      rw [← hs9_mem]; exact hs9_pl.2.2 i hi
    have hs10_17 : s10.reg 17#5 = v3 := by rw [hs10_eq]; exact hs9_17
    have hs10_13 : s10.reg 13#5 = addr dstAddr := by rw [hs10_eq]; exact hs9_13
    have hs10_src : s10.reg srcReg = addr srcAddr := by rw [hs10_eq]; exact hs9_src
    have hs10_2 : s10.reg 2#5 = s0.reg 2#5 := by rw [hs10_eq]; exact hs9_2
    have hs10_reg : ∀ r : Reg, r ≠ 16#5 → r ≠ 17#5 → s10.reg r = s0.reg r := fun r h16 h17 => by
      rw [hs10_eq]; exact hs9_reg r h16 h17

    -- Step 10: sd a7, 24(a3)
    let ev10 : Event := ⟨s10.pc, s10.reg 2#5, dataAccessesAt s10 (iSdDst 17#5 24#12), none⟩
    have hAddDst24 : addr dstAddr + 24#64 = addr (dstAddr + 24) := addr_add_nat dstAddr 24 (by unfold Fits at hDstFit; omega)
    have hdat10 : ev10.accesses = [⟨true, addr (dstAddr + 24), 8⟩] := by
      simp [ev10, dataAccessesAt, show (24#12 : BitVec 12).signExtend 64 = 24#64 from rfl, hs10_13, hAddDst24]
    obtain ⟨m11, hs10, hb11, hv11⟩ := step_sdDst_block m10 s10 e.base 17#5 baseOff 0x2c 24#12 24#64 rfl (dstAddr + 24)
      hb10 hv10 hs10_pl hIm hs10_pc (by rw [hs10_13, hAddDst24]) hDstFit24 hDstAl24 hWinDst24 hBaseOff (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))
    obtain ⟨s11, hs11_def⟩ : ∃ s11, s11 = cpuStep s10 (iSdDst 17#5 24#12) := ⟨_, rfl⟩
    let mem2 := store64Mem mem2a (addr (dstAddr + 24)) v3
    have hs11_eq : s11 = { cpuAdvance s10 4 with mem := mem2 } := by
      rw [hs11_def, cpuStep_sdDst, show (24#12 : BitVec 12).signExtend 64 = 24#64 from rfl, hs10_13, hAddDst24, hs10_17, hs10_mem]
    rw [hs10_13, hAddDst24, hs10_17, hs10_mem] at hv11; rw [← hs11_eq] at hv11
    have hs11_pc : s11.pc = e.base + BitVec.ofNat 64 (baseOff + 0x30) := by
      rw [hs11_eq]; dsimp only [cpuAdvance]; rw [hs10_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hs11_mem : s11.mem = mem2 := by rw [hs11_eq]
    have hs11_pl : CodePlaced e.base s11.mem := by
      rw [hs11_mem]; apply hPl_write; intro i hi; dsimp only [mem2]
      rw [store64Mem_outside _ (dstAddr + 24) _ hDstFit24 _ (hCodeNotDst (dstAddr + 24) hDstFit24 (fun _ h => ⟨by unfold Within at h; omega, by unfold Within at h; omega⟩) i hi)]
      rw [← hs10_mem]; exact hs10_pl.2.2 i hi
    have hs11_13 : s11.reg 13#5 = addr dstAddr := by rw [hs11_eq]; exact hs10_13
    have hs11_src : s11.reg srcReg = addr srcAddr := by rw [hs11_eq]; exact hs10_src
    have hs11_2 : s11.reg 2#5 = s0.reg 2#5 := by rw [hs11_eq]; exact hs10_2
    have hs11_reg : ∀ r : Reg, r ≠ 16#5 → r ≠ 17#5 → s11.reg r = s0.reg r := fun r h16 h17 => by
      rw [hs11_eq]; exact hs10_reg r h16 h17

    have hmem2_src : ∀ j, j < 40 → mem2 (addr (srcAddr + j)) = s0.mem (addr (srcAddr + j)) := by
      intro j hj
      have hnw : ¬Within dstAddr 40 (addr (srcAddr + j)) := by
        have hlt : srcAddr + j < 2 ^ 64 := by unfold Fits at hSrcFit; omega
        unfold Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
        unfold Apart at hApart; omega
      have hnw16 : ¬Within (dstAddr + 16) 8 (addr (srcAddr + j)) := fun h => hnw ⟨by unfold Within at h; omega, by unfold Within at h; omega⟩
      have hnw24 : ¬Within (dstAddr + 24) 8 (addr (srcAddr + j)) := fun h => hnw ⟨by unfold Within at h; omega, by unfold Within at h; omega⟩
      dsimp only [mem2, mem2a]
      rw [store64Mem_outside _ (dstAddr + 24) v3 hDstFit24 _ hnw24, store64Mem_outside _ (dstAddr + 16) v2 hDstFit16 _ hnw16, hmem1_src j hj]

    -- Step 11: ld a6, 32(srcReg)
    let ev11 : Event := ⟨s11.pc, s11.reg 2#5, dataAccessesAt s11 (iLdSrc srcReg 16#5 32#12), none⟩
    have hAddSrc32 : addr srcAddr + 32#64 = addr (srcAddr + 32) := addr_add_nat srcAddr 32 (by unfold Fits at hSrcFit; omega)
    have hdat11 : ev11.accesses = [⟨false, addr (srcAddr + 32), 8⟩] := by
      simp [ev11, dataAccessesAt, show (32#12 : BitVec 12).signExtend 64 = 32#64 from rfl, hs11_src, hAddSrc32]
    obtain ⟨m12, hs11, hb12, hv12⟩ := step_ldSrc_block m11 s11 e.base srcReg 16#5 baseOff 0x30 32#12 32#64 rfl (srcAddr + 32)
      hb11 hv11 hs11_pl hIm hs11_pc (by rw [hs11_src, hAddSrc32]) hSrcFit32 hSrcAl32 hWinSrc32 hSpanSrc32 hCode (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))))
    obtain ⟨s12, hs12_def⟩ : ∃ s12, s12 = cpuStep s11 (iLdSrc srcReg 16#5 32#12) := ⟨_, rfl⟩
    have hs12_v4 : read64Mem mem2 (addr (srcAddr + 32)) = v4 :=
      read64Mem_congr mem2 s0.mem (srcAddr + 32) hSrcFit32 fun j hj => by
        rw [show srcAddr + 32 + j = srcAddr + (32 + j) by omega]; exact hmem2_src (32 + j) (by omega)
    have hs12_eq : s12 = cpuPut (cpuAdvance s11 4) 16#5 v4 := by
      rw [hs12_def, cpuStep_ldSrc, show (32#12 : BitVec 12).signExtend 64 = 32#64 from rfl, hs11_src, hAddSrc32, hs11_mem, hs12_v4]
    rw [hs11_src, hAddSrc32, hs11_mem, hs12_v4] at hv12; rw [← hs12_eq] at hv12
    have hs12_pc : s12.pc = e.base + BitVec.ofNat 64 (baseOff + 0x34) := by
      rw [hs12_eq, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs11_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hs12_mem : s12.mem = mem2 := by rw [hs12_eq, cpuPut_mem, cpuAdvance_mem, hs11_mem]
    have hs12_pl : CodePlaced e.base s12.mem := by rw [hs12_mem, ← hs11_mem]; exact hs11_pl
    have hs12_16 : s12.reg 16#5 = v4 := by rw [hs12_eq, cpuPut_reg_eq _ (by decide)]
    have hs12_13 : s12.reg 13#5 = addr dstAddr := by rw [hs12_eq, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs11_13]
    have hs12_2 : s12.reg 2#5 = s0.reg 2#5 := by rw [hs12_eq, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs11_2]
    have hs12_reg : ∀ r : Reg, r ≠ 16#5 → r ≠ 17#5 → s12.reg r = s0.reg r := fun r h16 h17 => by
      by_cases h0 : r = 0#5
      · subst h0; rfl
      · rw [hs12_eq, cpuPut_reg_ne _ h0 h16, cpuAdvance_reg]; exact hs11_reg r h16 h17

    -- Step 12: sd a6, 32(a3)
    let ev12 : Event := ⟨s12.pc, s12.reg 2#5, dataAccessesAt s12 (iSdDst 16#5 32#12), none⟩
    have hAddDst32 : addr dstAddr + 32#64 = addr (dstAddr + 32) := addr_add_nat dstAddr 32 (by unfold Fits at hDstFit; omega)
    have hdat12 : ev12.accesses = [⟨true, addr (dstAddr + 32), 8⟩] := by
      simp [ev12, dataAccessesAt, show (32#12 : BitVec 12).signExtend 64 = 32#64 from rfl, hs12_13, hAddDst32]
    obtain ⟨m13, hs12, hb13, hv13⟩ := step_sdDst_block m12 s12 e.base 16#5 baseOff 0x34 32#12 32#64 rfl (dstAddr + 32)
      hb12 hv12 hs12_pl hIm hs12_pc (by rw [hs12_13, hAddDst32]) hDstFit32 hDstAl32 hWinDst32 hBaseOff (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))
    obtain ⟨s13, hs13_def⟩ : ∃ s13, s13 = cpuStep s12 (iSdDst 16#5 32#12) := ⟨_, rfl⟩
    let mem3 := store64Mem mem2 (addr (dstAddr + 32)) v4
    have hs13_eq : s13 = { cpuAdvance s12 4 with mem := mem3 } := by
      rw [hs13_def, cpuStep_sdDst, show (32#12 : BitVec 12).signExtend 64 = 32#64 from rfl, hs12_13, hAddDst32, hs12_16, hs12_mem]
    rw [hs12_13, hAddDst32, hs12_16, hs12_mem] at hv13; rw [← hs13_eq] at hv13
    have hs13_pc : s13.pc = e.base + BitVec.ofNat 64 (baseOff + 0x38) := by
      rw [hs13_eq]; dsimp only [cpuAdvance]; rw [hs12_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hs13_mem : s13.mem = mem3 := by rw [hs13_eq]
    have hs13_pl : CodePlaced e.base s13.mem := by
      rw [hs13_mem]; apply hPl_write; intro i hi; dsimp only [mem3]
      rw [store64Mem_outside _ (dstAddr + 32) _ hDstFit32 _ (hCodeNotDst (dstAddr + 32) hDstFit32 (fun _ h => ⟨by unfold Within at h; omega, by unfold Within at h; omega⟩) i hi)]
      rw [← hs12_mem]; exact hs12_pl.2.2 i hi
    have hs13_reg : ∀ r : Reg, r ≠ 16#5 → r ≠ 17#5 → s13.reg r = s0.reg r := fun r h16 h17 => by
      rw [hs13_eq]; exact hs12_reg r h16 h17

    let evs : List Event := [ev0, ev1, ev2, ev3, ev4, ev5, ev6, ev7, ev8, ev9, ev10, ev11, ev12]
    refine ⟨m13, s13, evs, ?_, hb13, hv13, hs13_pc, hs13_pl, hs13_reg, ?_, ?_, ?_⟩
    · intro mRest sRest evRest hRest
      exact
        GenericSailWalk.step (by rfl) hs0 hs1_def hv1
        (GenericSailWalk.step (by rfl) hs1 hs2_def hv2
        (GenericSailWalk.step (by rfl) hs2 hs3_def hv3
        (GenericSailWalk.step (by rfl) hs3 hs4_def hv4
        (GenericSailWalk.step (by rfl) hs4 hs5_def hv5
        (GenericSailWalk.step (by rfl) hs5 hs6_def hv6
        (GenericSailWalk.step (by rfl) hs6 hs7_def hv7
        (GenericSailWalk.step (by rfl) hs7 hs8_def hv8
        (GenericSailWalk.step (by rfl) hs8 hs9_def hv9
        (GenericSailWalk.step (by rfl) hs9 hs10_def hv10
        (GenericSailWalk.step (by rfl) hs10 hs11_def hv11
        (GenericSailWalk.step (by rfl) hs11 hs12_def hv12
        (GenericSailWalk.step (by rfl) hs12 hs13_def hv13 hRest))))))))))))
    · intro p hnw
      have hnw0  : ¬Within dstAddr 8 p        := fun h => hnw ⟨by unfold Within at h; omega, by unfold Within at h; omega⟩
      have hnw8  : ¬Within (dstAddr + 8) 8 p  := fun h => hnw ⟨by unfold Within at h; omega, by unfold Within at h; omega⟩
      have hnw16 : ¬Within (dstAddr + 16) 8 p := fun h => hnw ⟨by unfold Within at h; omega, by unfold Within at h; omega⟩
      have hnw24 : ¬Within (dstAddr + 24) 8 p := fun h => hnw ⟨by unfold Within at h; omega, by unfold Within at h; omega⟩
      have hnw32 : ¬Within (dstAddr + 32) 8 p := fun h => hnw ⟨by unfold Within at h; omega, by unfold Within at h; omega⟩
      rw [hs13_mem]
      dsimp only [mem3, mem2, mem2a, mem1, mem1a]
      rw [store64Mem_outside _ (dstAddr + 32) v4 hDstFit32 p hnw32,
        store64Mem_outside _ (dstAddr + 24) v3 hDstFit24 p hnw24,
        store64Mem_outside _ (dstAddr + 16) v2 hDstFit16 p hnw16,
        store64Mem_outside _ (dstAddr + 8) v1 hDstFit8 p hnw8,
        store64Mem_outside _ dstAddr v0 hDstFit0 p hnw0]
    · intro ev hev
      simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rfl
      · exact hs1_2
      · exact hs2_2
      · exact hs3_2
      · exact hs4_2
      · exact hs5_2
      · exact hs6_2
      · exact hs7_2
      · exact hs8_2
      · exact hs9_2
      · exact hs10_2
      · exact hs11_2
      · exact hs12_2
    · simp only [hlt, ↓reduceIte]
      refine ⟨?_, ?_, ?_, ?_, rfl⟩
      · intro i hi
        rw [hs13_mem]
        rcases (by omega : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) ∨ 32 ≤ i) with
          h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | h
        · have hlt_d : dstAddr + i < 2 ^ 64 := by unfold Fits at hDstFit; omega
          have hnw8  : ¬Within (dstAddr + 8) 8 (addr (dstAddr + i))  := by unfold Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_d]; omega
          have hnw16 : ¬Within (dstAddr + 16) 8 (addr (dstAddr + i)) := by unfold Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_d]; omega
          have hnw24 : ¬Within (dstAddr + 24) 8 (addr (dstAddr + i)) := by unfold Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_d]; omega
          have hnw32 : ¬Within (dstAddr + 32) 8 (addr (dstAddr + i)) := by unfold Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_d]; omega
          dsimp only [mem3, mem2, mem2a, mem1, mem1a]
          rw [store64Mem_outside _ (dstAddr + 32) v4 hDstFit32 _ hnw32,
            store64Mem_outside _ (dstAddr + 24) v3 hDstFit24 _ hnw24,
            store64Mem_outside _ (dstAddr + 16) v2 hDstFit16 _ hnw16,
            store64Mem_outside _ (dstAddr + 8) v1 hDstFit8 _ hnw8,
            store64Mem_byte s0.mem dstAddr v0 hDstFit0 i h]
          exact read64Mem_extractLsb_byte s0.mem srcAddr hSrcFit0 i h
        · have hlt_d : dstAddr + i < 2 ^ 64 := by unfold Fits at hDstFit; omega
          have hnw16 : ¬Within (dstAddr + 16) 8 (addr (dstAddr + i)) := by unfold Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_d]; omega
          have hnw24 : ¬Within (dstAddr + 24) 8 (addr (dstAddr + i)) := by unfold Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_d]; omega
          have hnw32 : ¬Within (dstAddr + 32) 8 (addr (dstAddr + i)) := by unfold Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_d]; omega
          dsimp only [mem3, mem2, mem2a, mem1]
          rw [store64Mem_outside _ (dstAddr + 32) v4 hDstFit32 _ hnw32,
            store64Mem_outside _ (dstAddr + 24) v3 hDstFit24 _ hnw24,
            store64Mem_outside _ (dstAddr + 16) v2 hDstFit16 _ hnw16,
            show dstAddr + i = (dstAddr + 8) + (i - 8) by omega,
            store64Mem_byte mem1a (dstAddr + 8) v1 hDstFit8 (i - 8) (by omega),
            show srcAddr + i = (srcAddr + 8) + (i - 8) by omega]
          exact read64Mem_extractLsb_byte s0.mem (srcAddr + 8) hSrcFit8 (i - 8) (by omega)
        · have hlt_d : dstAddr + i < 2 ^ 64 := by unfold Fits at hDstFit; omega
          have hnw24 : ¬Within (dstAddr + 24) 8 (addr (dstAddr + i)) := by unfold Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_d]; omega
          have hnw32 : ¬Within (dstAddr + 32) 8 (addr (dstAddr + i)) := by unfold Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_d]; omega
          dsimp only [mem3, mem2, mem2a]
          rw [store64Mem_outside _ (dstAddr + 32) v4 hDstFit32 _ hnw32,
            store64Mem_outside _ (dstAddr + 24) v3 hDstFit24 _ hnw24,
            show dstAddr + i = (dstAddr + 16) + (i - 16) by omega,
            store64Mem_byte mem1 (dstAddr + 16) v2 hDstFit16 (i - 16) (by omega),
            show srcAddr + i = (srcAddr + 16) + (i - 16) by omega]
          exact read64Mem_extractLsb_byte s0.mem (srcAddr + 16) hSrcFit16 (i - 16) (by omega)
        · have hlt_d : dstAddr + i < 2 ^ 64 := by unfold Fits at hDstFit; omega
          have hnw32 : ¬Within (dstAddr + 32) 8 (addr (dstAddr + i)) := by unfold Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_d]; omega
          dsimp only [mem3, mem2]
          rw [store64Mem_outside _ (dstAddr + 32) v4 hDstFit32 _ hnw32,
            show dstAddr + i = (dstAddr + 24) + (i - 24) by omega,
            store64Mem_byte mem2a (dstAddr + 24) v3 hDstFit24 (i - 24) (by omega),
            show srcAddr + i = (srcAddr + 24) + (i - 24) by omega]
          exact read64Mem_extractLsb_byte s0.mem (srcAddr + 24) hSrcFit24 (i - 24) (by omega)
        · dsimp only [mem3]
          rw [show dstAddr + i = (dstAddr + 32) + (i - 32) by omega,
            store64Mem_byte mem2 (dstAddr + 32) v4 hDstFit32 (i - 32) (by omega),
            show srcAddr + i = (srcAddr + 32) + (i - 32) by omega]
          exact read64Mem_extractLsb_byte s0.mem (srcAddr + 32) hSrcFit32 (i - 32) (by omega)
      · dsimp only [evs]
        rw [(dataBytes_of_read8 e _ _ _ hdat0).1, (dataBytes_of_read8 e _ _ _ hdat1).1,
          dataBytes_of_empty e false _ _ hdat2, (dataBytes_of_read8 e _ _ _ hdat3).1,
          (dataBytes_of_read8 e _ _ _ hdat4).1, (dataBytes_of_write8 e _ _ _ hdat5).2,
          (dataBytes_of_write8 e _ _ _ hdat6).2, (dataBytes_of_read8 e _ _ _ hdat7).1,
          (dataBytes_of_read8 e _ _ _ hdat8).1, (dataBytes_of_write8 e _ _ _ hdat9).2,
          (dataBytes_of_write8 e _ _ _ hdat10).2, (dataBytes_of_read8 e _ _ _ hdat11).1,
          (dataBytes_of_write8 e _ _ _ hdat12).2, dataBytes_nil, List.append_nil]
        simp only [List.filter_append, List.append_assoc]
      · dsimp only [evs]
        rw [(dataBytes_of_read8 e _ _ _ hdat0).2, (dataBytes_of_read8 e _ _ _ hdat1).2,
          dataBytes_of_empty e true _ _ hdat2, (dataBytes_of_read8 e _ _ _ hdat3).2,
          (dataBytes_of_read8 e _ _ _ hdat4).2, (dataBytes_of_write8 e _ _ _ hdat5).1,
          (dataBytes_of_write8 e _ _ _ hdat6).1, (dataBytes_of_read8 e _ _ _ hdat7).2,
          (dataBytes_of_read8 e _ _ _ hdat8).2, (dataBytes_of_write8 e _ _ _ hdat9).1,
          (dataBytes_of_write8 e _ _ _ hdat10).1, (dataBytes_of_read8 e _ _ _ hdat11).2,
          (dataBytes_of_write8 e _ _ _ hdat12).1, dataBytes_nil, List.append_nil]
        simp only [List.filter_append, List.append_assoc]
      · dsimp only [evs, ev0, ev1, ev2, ev3, ev4, ev5, ev6, ev7, ev8, ev9, ev10, ev11, ev12]
        rfl
  · -- Branch TAKEN: jump +44 (baseOff + 0x0c + 44 = baseOff + 0x38)
    have htk : (s2.reg 16#5).toNat ≤ (s2.reg 17#5).toNat := by rw [hv0_nat, hold_nat]; omega
    have hs3_eq : s3 = { s2 with pc := s2.pc + 44#64 } := by rw [hs3_def, cpuStep_bgeu, ite_eq_left htk]
    have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (baseOff + 0x38) := by
      rw [hs3_eq]; dsimp only; rw [hs2_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hs3_mem : s3.mem = s0.mem := by rw [hs3_eq]; exact hs2_mem
    have hs3_pl : CodePlaced e.base s3.mem := by rw [hs3_mem]; exact hPl0
    have hs3_2 : s3.reg 2#5 = s0.reg 2#5 := by rw [hs3_eq]; exact hs2_2
    have hs3_reg : ∀ r : Reg, r ≠ 16#5 → r ≠ 17#5 → s3.reg r = s0.reg r := fun r h16 h17 => by
      rw [hs3_eq]; exact hs2_reg r h16 h17
    let evs : List Event := [ev0, ev1, ev2]
    refine ⟨m3, s3, evs, ?_, hb3, hv3, hs3_pc, hs3_pl, hs3_reg, fun p _ => by rw [hs3_mem], ?_, ?_⟩
    · intro mRest sRest evRest hRest
      exact
        GenericSailWalk.step (by rfl) hs0 hs1_def hv1
        (GenericSailWalk.step (by rfl) hs1 hs2_def hv2
        (GenericSailWalk.step (by rfl) hs2 hs3_def hv3 hRest))
    · intro ev hev
      simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl
      · rfl
      · exact hs1_2
      · exact hs2_2
    · simp only [hlt, ↓reduceIte]
      refine ⟨hs3_mem, ?_, ?_, ?_, rfl⟩
      · dsimp only [evs]
        rw [(dataBytes_of_read8 e _ _ _ hdat0).1, (dataBytes_of_read8 e _ _ _ hdat1).1,
          dataBytes_of_empty e false _ _ hdat2, dataBytes_nil, List.append_nil]
        simp only [List.filter_append]
      · dsimp only [evs]
        rw [(dataBytes_of_read8 e _ _ _ hdat0).2, (dataBytes_of_read8 e _ _ _ hdat1).2,
          dataBytes_of_empty e true _ _ hdat2, dataBytes_nil]
      · dsimp only [evs, ev0, ev1, ev2]; rfl

/-! ## Expected Traces & Top-Level `eval_fn` -/

private def expectedReads (e : Env) (m : Lantern.Reference.Memory) (a : Args) :
    List Lantern.Reference.Address :=
  let justPtr := a.store + STORE_JUSTIFIED_CHECKPOINT_OFFSET
  let finPtr := a.store + STORE_FINALIZED_CHECKPOINT_OFFSET
  let r1 :=
    if u64At m justPtr < u64At m a.justified then
      (List.range 8).map (fun j => addr a.justified + BitVec.ofNat 64 j) ++
      (List.range 8).map (fun j => addr justPtr + BitVec.ofNat 64 j) ++
      (List.range 8).map (fun j => addr a.justified + BitVec.ofNat 64 j) ++
      (List.range 8).map (fun j => addr (a.justified + 8) + BitVec.ofNat 64 j) ++
      (List.range 8).map (fun j => addr (a.justified + 16) + BitVec.ofNat 64 j) ++
      (List.range 8).map (fun j => addr (a.justified + 24) + BitVec.ofNat 64 j) ++
      (List.range 8).map (fun j => addr (a.justified + 32) + BitVec.ofNat 64 j)
    else
      (List.range 8).map (fun j => addr a.justified + BitVec.ofNat 64 j) ++
      (List.range 8).map (fun j => addr justPtr + BitVec.ofNat 64 j)
  let r2 :=
    if u64At m finPtr < u64At m a.finalized then
      (List.range 8).map (fun j => addr a.finalized + BitVec.ofNat 64 j) ++
      (List.range 8).map (fun j => addr finPtr + BitVec.ofNat 64 j) ++
      (List.range 8).map (fun j => addr a.finalized + BitVec.ofNat 64 j) ++
      (List.range 8).map (fun j => addr (a.finalized + 8) + BitVec.ofNat 64 j) ++
      (List.range 8).map (fun j => addr (a.finalized + 16) + BitVec.ofNat 64 j) ++
      (List.range 8).map (fun j => addr (a.finalized + 24) + BitVec.ofNat 64 j) ++
      (List.range 8).map (fun j => addr (a.finalized + 32) + BitVec.ofNat 64 j)
    else
      (List.range 8).map (fun j => addr a.finalized + BitVec.ofNat 64 j) ++
      (List.range 8).map (fun j => addr finPtr + BitVec.ofNat 64 j)
  (r1 ++ r2).filter (pubFilter e)

private def expectedWrites (e : Env) (m : Lantern.Reference.Memory) (a : Args) :
    List Lantern.Reference.Address :=
  let justPtr := a.store + STORE_JUSTIFIED_CHECKPOINT_OFFSET
  let finPtr := a.store + STORE_FINALIZED_CHECKPOINT_OFFSET
  let w1 :=
    if u64At m justPtr < u64At m a.justified then
      (List.range 8).map (fun j => addr justPtr + BitVec.ofNat 64 j) ++
      (List.range 8).map (fun j => addr (justPtr + 8) + BitVec.ofNat 64 j) ++
      (List.range 8).map (fun j => addr (justPtr + 16) + BitVec.ofNat 64 j) ++
      (List.range 8).map (fun j => addr (justPtr + 24) + BitVec.ofNat 64 j) ++
      (List.range 8).map (fun j => addr (justPtr + 32) + BitVec.ofNat 64 j)
    else []
  let w2 :=
    if u64At m finPtr < u64At m a.finalized then
      (List.range 8).map (fun j => addr finPtr + BitVec.ofNat 64 j) ++
      (List.range 8).map (fun j => addr (finPtr + 8) + BitVec.ofNat 64 j) ++
      (List.range 8).map (fun j => addr (finPtr + 16) + BitVec.ofNat 64 j) ++
      (List.range 8).map (fun j => addr (finPtr + 24) + BitVec.ofNat 64 j) ++
      (List.range 8).map (fun j => addr (finPtr + 32) + BitVec.ofNat 64 j)
    else []
  (w1 ++ w2).filter (pubFilter e)

private def expectedSteps (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  let justPtr := a.store + STORE_JUSTIFIED_CHECKPOINT_OFFSET
  let finPtr := a.store + STORE_FINALIZED_CHECKPOINT_OFFSET
  3 + (if u64At m justPtr < u64At m a.justified then 13 else 3) +
    (if u64At m finPtr < u64At m a.finalized then 13 else 3)

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hEnt : spec.entry m a) (hImg : HasImage e)
    (hAdm : Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m) :
    ∃ mf f evs,
      SailWalk e.canRead e.sail e.cpu mf f evs ∧
      spec.Guarantees .riscv64 stepBound (Contract.stack e) m a (Contract.project e f evs) ∧
      Returned e ⟨mf, f⟩ ∧
      (Contract.project e f evs).reads = expectedReads e m a ∧
      (Contract.project e f evs).writes = expectedWrites e m a ∧
      (Contract.project e f evs).calls = [] ∧
      (Contract.project e f evs).effects = [] ∧
      (Contract.project e f evs).steps = expectedSteps m a := by
  rcases hEnt with ⟨hStoreAl, hStoreFit, hJustAl, hJustFit, hFinAl, hFinFit, hApartJust, hApartFin⟩
  rcases hImg with ⟨hTextProp, hEntryProp, hViewProp, hBoardProp, hPlacedProp, hImProp, hExecProp⟩
  have hBoard0 : ScalarBoard e.sail := (hBoardProp ▸ hAdm.board).1
  have hAgree0 : StateAgrees e.canRead e.sail e.cpu := hViewProp ▸ hAdm.view
  have hPl0 : CodePlaced e.base e.cpu.mem := hPlacedProp ▸ hAdm.placed
  have hIm : ∀ q, Within e.base.toNat fetchTextBytes q → e.canRead q 1 = true := hImProp ▸ hAdm.imageRead
  have hPc0 : e.cpu.pc = e.base + BitVec.ofNat 64 0 := by rw [hAdm.pc, hEntryProp]
  have hA0 : e.cpu.reg 10#5 = addr a.store := hAdm.argRegs 0 (by simp [argsList, Lantern.Reference.UpdateCheckpoints.argsList])
  have hA1 : e.cpu.reg 11#5 = addr a.justified := hAdm.argRegs 1 (by simp [argsList, Lantern.Reference.UpdateCheckpoints.argsList])
  have hA2 : e.cpu.reg 12#5 = addr a.finalized := hAdm.argRegs 2 (by simp [argsList, Lantern.Reference.UpdateCheckpoints.argsList])

  let justPtr := a.store + STORE_JUSTIFIED_CHECKPOINT_OFFSET
  let finPtr := a.store + STORE_FINALIZED_CHECKPOINT_OFFSET
  have hJustPtrAl : justPtr % 8 = 0 := by unfold justPtr STORE_JUSTIFIED_CHECKPOINT_OFFSET; omega
  have hFinPtrAl  : finPtr % 8 = 0  := by unfold finPtr STORE_FINALIZED_CHECKPOINT_OFFSET; omega
  have hJustPtrFit : Fits justPtr 40 := by
    unfold Fits STORE_FIXED STORE_CONFIG_OFFSET CONFIG_SIZE at hStoreFit
    dsimp only [justPtr]; unfold Fits STORE_JUSTIFIED_CHECKPOINT_OFFSET; omega
  have hFinPtrFit : Fits finPtr 40 := by
    unfold Fits STORE_FIXED STORE_CONFIG_OFFSET CONFIG_SIZE at hStoreFit
    dsimp only [finPtr]; unfold Fits STORE_FINALIZED_CHECKPOINT_OFFSET; omega
  have hJustApartPair : Apart justPtr 40 a.justified 40 := by
    unfold Apart at hApartJust ⊢; dsimp only [justPtr]
    unfold STORE_JUSTIFIED_CHECKPOINT_OFFSET CHECKPOINT_BYTES at *; omega
  have hFinApartPair : Apart finPtr 40 a.finalized 40 := by
    unfold Apart at hApartFin ⊢; dsimp only [finPtr]
    unfold STORE_JUSTIFIED_CHECKPOINT_OFFSET STORE_FINALIZED_CHECKPOINT_OFFSET CHECKPOINT_BYTES at *; omega
  have hJustNotImg : ∀ p, Within justPtr 40 p → ¬Contract.image e p := fun p hp => hAdm.dataApart p (Or.inl hp)
  have hFinNotImg : ∀ p, Within finPtr 40 p → ¬Contract.image e p := fun p hp => hAdm.dataApart p (Or.inr hp)

  -- Step 0: addi a3, a0, 24
  let evA1 : Event := ⟨e.cpu.pc, e.cpu.reg 2#5, dataAccessesAt e.cpu iAddi24, none⟩
  obtain ⟨m1, hsA1, hb1, hv1⟩ := step_addi_imm e.sail e.cpu e.base 0x00 (by decide) (by decide)
    0x01850693#32 rw_00 (by decide) 0x018#12 24#64 rfl 10#5 13#5
    (dec_iAddi24 e.sail hBoard0.bare) hBoard0 hAgree0 hPl0 hIm hPc0
  obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = cpuStep e.cpu iAddi24 := ⟨_, rfl⟩
  have hs1_eq : s1 = cpuPut (cpuAdvance e.cpu 4) 13#5 (addr justPtr) := by
    rw [hs1_def, cpuStep_addi24, hA0]
    exact congrArg (cpuPut (cpuAdvance e.cpu 4) 13#5)
      (addr_add_nat a.store 24 (by unfold Fits STORE_FIXED STORE_CONFIG_OFFSET CONFIG_SIZE at hStoreFit; omega))
  rw [hA0, addr_add_nat a.store 24 (by unfold Fits STORE_FIXED STORE_CONFIG_OFFSET CONFIG_SIZE at hStoreFit; omega)] at hv1
  change StateAgrees e.canRead m1 (cpuPut (cpuAdvance e.cpu 4) 13#5 (addr justPtr)) at hv1
  rw [← hs1_eq] at hv1
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (0x00 + 0x04) := by
    rw [hs1_eq, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hPc0, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs1_mem : s1.mem = e.cpu.mem := by rw [hs1_eq, cpuPut_mem, cpuAdvance_mem]
  have hs1_pl : CodePlaced e.base s1.mem := by rw [hs1_mem]; exact hPl0
  have hs1_13 : s1.reg 13#5 = addr justPtr := by rw [hs1_eq, cpuPut_reg_eq _ (by decide)]
  have hs1_10 : s1.reg 10#5 = addr a.store := by rw [hs1_eq, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hA0]
  have hs1_11 : s1.reg 11#5 = addr a.justified := by rw [hs1_eq, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hA1]
  have hs1_12 : s1.reg 12#5 = addr a.finalized := by rw [hs1_eq, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hA2]
  have hs1_1  : s1.reg 1#5  = e.cpu.reg 1#5 := by rw [hs1_eq, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]
  have hs1_2  : s1.reg 2#5  = e.cpu.reg 2#5 := by rw [hs1_eq, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]
  have hs1_pr : ∀ r ∈ lp64dPreservedRegs, s1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := fun r hr => by
    have ⟨h0, _, hne13, _, _⟩ := lp64d_preserved_ne hr
    rw [hs1_eq, cpuPut_reg_ne _ h0 hne13, cpuAdvance_reg]

  -- Block 1: RAISE justified -> store+24
  obtain ⟨m2, s2, evs1, hWalkB1, hb2, hv2, hs2_pc, hs2_pl, hs2_reg, hs2_unch, hs2_sp, hPost1⟩ :=
    eval_raise e m a ⟨hTextProp, hEntryProp, hViewProp, hBoardProp, hPlacedProp, hImProp, hExecProp⟩ hAdm
      m1 s1 11#5 0x00 justPtr a.justified (Or.inl ⟨rfl, rfl⟩)
      hb1 hv1 hs1_pl hs1_pc hs1_13 hs1_11 hJustPtrAl hJustPtrFit hJustAl hJustFit hJustApartPair
      (fun p hp => hAdm.readPerm p (Or.inr (Or.inr (Or.inl hp))))
      (fun p hp => hAdm.writePerm p (Or.inl hp))
      hJustNotImg
  have hs2_10 : s2.reg 10#5 = addr a.store := by rw [hs2_reg 10#5 (by decide) (by decide), hs1_10]
  have hs2_12 : s2.reg 12#5 = addr a.finalized := by rw [hs2_reg 12#5 (by decide) (by decide), hs1_12]
  have hs2_1  : s2.reg 1#5  = e.cpu.reg 1#5 := by rw [hs2_reg 1#5 (by decide) (by decide), hs1_1]
  have hs2_2  : s2.reg 2#5  = e.cpu.reg 2#5 := by rw [hs2_reg 2#5 (by decide) (by decide), hs1_2]
  have hs2_pr : ∀ r ∈ lp64dPreservedRegs, s2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := fun r hr => by
    have ⟨_, _, _, hne16, hne17⟩ := lp64d_preserved_ne hr
    rw [hs2_reg _ hne16 hne17, hs1_pr r hr]

  -- Step 14: addi a3, a0, 64
  let evA2 : Event := ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 iAddi64, none⟩
  obtain ⟨m3, hsA2, hb3, hv3⟩ := step_addi_imm m2 s2 e.base 0x38 (by decide) (by decide)
    0x04050693#32 rw_38 (by decide) 0x040#12 64#64 rfl 10#5 13#5
    (dec_iAddi64 m2 hb2.bare) hb2 hv2 hs2_pl hIm hs2_pc
  obtain ⟨s3, hs3_def⟩ : ∃ s3, s3 = cpuStep s2 iAddi64 := ⟨_, rfl⟩
  have hs3_eq : s3 = cpuPut (cpuAdvance s2 4) 13#5 (addr finPtr) := by
    rw [hs3_def, cpuStep_addi64, hs2_10]
    exact congrArg (cpuPut (cpuAdvance s2 4) 13#5)
      (addr_add_nat a.store 64 (by unfold Fits STORE_FIXED STORE_CONFIG_OFFSET CONFIG_SIZE at hStoreFit; omega))
  rw [hs2_10, addr_add_nat a.store 64 (by unfold Fits STORE_FIXED STORE_CONFIG_OFFSET CONFIG_SIZE at hStoreFit; omega)] at hv3
  change StateAgrees e.canRead m3 (cpuPut (cpuAdvance s2 4) 13#5 (addr finPtr)) at hv3
  rw [← hs3_eq] at hv3
  have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (0x38 + 0x04) := by
    rw [hs3_eq, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs2_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs3_mem : s3.mem = s2.mem := by rw [hs3_eq, cpuPut_mem, cpuAdvance_mem]
  have hs3_pl : CodePlaced e.base s3.mem := by rw [hs3_mem]; exact hs2_pl
  have hs3_13 : s3.reg 13#5 = addr finPtr := by rw [hs3_eq, cpuPut_reg_eq _ (by decide)]
  have hs3_12 : s3.reg 12#5 = addr a.finalized := by rw [hs3_eq, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs2_12]
  have hs3_1  : s3.reg 1#5  = e.cpu.reg 1#5 := by rw [hs3_eq, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs2_1]
  have hs3_2  : s3.reg 2#5  = e.cpu.reg 2#5 := by rw [hs3_eq, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs2_2]
  have hs3_pr : ∀ r ∈ lp64dPreservedRegs, s3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := fun r hr => by
    have ⟨h0, _, hne13, _, _⟩ := lp64d_preserved_ne hr
    rw [hs3_eq, cpuPut_reg_ne _ h0 hne13, cpuAdvance_reg, hs2_pr r hr]

  -- Block 2: RAISE finalized -> store+64
  obtain ⟨m4, s4, evs2, hWalkB2, hb4, hv4, hs4_pc, hs4_pl, hs4_reg, hs4_unch, hs4_sp, hPost2⟩ :=
    eval_raise e m a ⟨hTextProp, hEntryProp, hViewProp, hBoardProp, hPlacedProp, hImProp, hExecProp⟩ hAdm
      m3 s3 12#5 0x38 finPtr a.finalized (Or.inr ⟨rfl, rfl⟩)
      hb3 hv3 hs3_pl hs3_pc hs3_13 hs3_12 hFinPtrAl hFinPtrFit hFinAl hFinFit hFinApartPair
      (fun p hp => hAdm.readPerm p (Or.inr (Or.inr (Or.inr hp))))
      (fun p hp => hAdm.writePerm p (Or.inr hp))
      hFinNotImg
  have hs4_1 : s4.reg 1#5 = e.cpu.reg 1#5 := by rw [hs4_reg 1#5 (by decide) (by decide), hs3_1]
  have hs4_2 : s4.reg 2#5 = e.cpu.reg 2#5 := by rw [hs4_reg 2#5 (by decide) (by decide), hs3_2]
  have hs4_pr : ∀ r ∈ lp64dPreservedRegs, s4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := fun r hr => by
    have ⟨_, _, _, hne16, hne17⟩ := lp64d_preserved_ne hr
    rw [hs4_reg _ hne16 hne17, hs3_pr r hr]

  -- Step 28: c.jr ra
  let evRet : Event := ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 iJr, none⟩
  have hra_even : (s4.reg 1#5).toNat % 2 = 0 := by rw [hs4_1]; exact hAdm.raEven
  obtain ⟨mf, hsRet, hbf, hvf⟩ := step_iJr m4 s4 e.base hb4 hv4 hs4_pl hIm hs4_pc hra_even
  obtain ⟨f, hf_def⟩ : ∃ f, f = cpuStep s4 iJr := ⟨_, rfl⟩
  rw [← hf_def] at hvf
  have hf_pc : f.pc = e.cpu.reg 1#5 := by
    rw [hf_def, cpuStep_jr]; dsimp only
    rw [hs4_1]; exact mask1_eq_of_even (e.cpu.reg 1#5) hAdm.raEven
  have hf_mem : f.mem = s4.mem := by rw [hf_def, cpuStep_jr]
  have hf_pr : ∀ r ∈ lp64dPreservedRegs, f.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := fun r hr => by
    rw [hf_def, cpuStep_jr]; exact hs4_pr r hr

  -- Combine SailWalk
  let evs : List Event := [evA1] ++ evs1 ++ [evA2] ++ evs2 ++ [evRet]
  have hWalkEnd : SailWalk e.canRead m4 s4 mf f [evRet] :=
    GenericSailWalk.last (by rfl) hsRet hf_def hvf
  have hWalkB2' : SailWalk e.canRead m3 s3 mf f (evs2 ++ [evRet]) := hWalkB2 mf f [evRet] hWalkEnd
  have hWalkA2 : SailWalk e.canRead m2 s2 mf f ([evA2] ++ (evs2 ++ [evRet])) :=
    GenericSailWalk.step (by rfl) hsA2 hs3_def hv3 hWalkB2'
  have hWalkB1' : SailWalk e.canRead m1 s1 mf f (evs1 ++ ([evA2] ++ (evs2 ++ [evRet]))) := hWalkB1 mf f _ hWalkA2
  have hWalk : SailWalk e.canRead e.sail e.cpu mf f evs := by
    simpa only [evs, List.append_assoc, List.cons_append, List.nil_append] using
      GenericSailWalk.step (by rfl) hsA1 hs1_def hv1 hWalkB1'

  -- Memory invariants
  have hm1 : ∀ p, s1.mem p = m p := fun p => by rw [hs1_mem, hAdm.memory]
  have huJustOld : u64At s1.mem justPtr = u64At m justPtr :=
    readLE_congr_mem s1.mem m justPtr 8 0 fun j hj => by simpa using hm1 _
  have huJustNew : u64At s1.mem a.justified = u64At m a.justified :=
    readLE_congr_mem s1.mem m a.justified 8 0 fun j hj => by simpa using hm1 _
  have hFinPtr_unch : ∀ i < 40, s3.mem (addr (finPtr + i)) = m (addr (finPtr + i)) := fun i hi => by
    have hnot : ¬Within justPtr 40 (addr (finPtr + i)) := by
      unfold Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hFinPtrFit; omega)]
      dsimp only [justPtr, finPtr]; unfold STORE_JUSTIFIED_CHECKPOINT_OFFSET STORE_FINALIZED_CHECKPOINT_OFFSET; omega
    rw [hs3_mem, hs2_unch _ hnot, hm1]
  have hFin_unch : ∀ i < 40, s3.mem (addr (a.finalized + i)) = m (addr (a.finalized + i)) := fun i hi => by
    have hnot : ¬Within justPtr 40 (addr (a.finalized + i)) := by
      unfold Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits CHECKPOINT_BYTES at hFinFit; omega)]
      unfold Apart at hApartFin; dsimp only [justPtr]; unfold STORE_JUSTIFIED_CHECKPOINT_OFFSET CHECKPOINT_BYTES at *; omega
    rw [hs3_mem, hs2_unch _ hnot, hm1]
  have huFinOld : u64At s3.mem finPtr = u64At m finPtr :=
    readLE_congr_mem s3.mem m finPtr 8 0 fun j hj => by simpa using hFinPtr_unch j (by omega)
  have huFinNew : u64At s3.mem a.finalized = u64At m a.finalized :=
    readLE_congr_mem s3.mem m a.finalized 8 0 fun j hj => by simpa using hFin_unch j (by omega)

  have hRet : Returned e ⟨mf, f⟩ := ⟨hf_pc, hf_pr⟩

  have hResult : spec.result m a (Contract.project e f evs).status (Contract.project e f evs).after := by
    change HoldsCheckpoint _ _ (expectedStore m a).justifiedCheckpoint ∧
      HoldsCheckpoint _ _ (expectedStore m a).finalizedCheckpoint
    rw [expectedStore_justifiedCheckpoint, expectedStore_finalizedCheckpoint]
    constructor
    · by_cases hj : u64At m justPtr < u64At m a.justified
      · have hj_s : u64At m (a.store + STORE_JUSTIFIED_CHECKPOINT_OFFSET) < u64At m a.justified := hj
        simp only [hj_s, ↓reduceIte]
        rw [holdsCheckpoint_checkpointAt_iff]
        intro i hi
        have hj' : u64At s1.mem justPtr < u64At s1.mem a.justified := by rw [huJustOld, huJustNew]; exact hj
        simp only [hj', ↓reduceIte] at hPost1
        have hnotFin : ¬Within finPtr 40 (addr (justPtr + i)) := by
          unfold Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hJustPtrFit; unfold CHECKPOINT_BYTES at hi; omega)]
          unfold CHECKPOINT_BYTES at hi; dsimp only [justPtr, finPtr]
          unfold STORE_JUSTIFIED_CHECKPOINT_OFFSET STORE_FINALIZED_CHECKPOINT_OFFSET; omega
        change f.mem (addr (justPtr + i)) = m (addr (a.justified + i))
        rw [hf_mem, hs4_unch _ hnotFin, hs3_mem, hPost1.1 i hi, hm1]
      · have hj_s : ¬(u64At m (a.store + STORE_JUSTIFIED_CHECKPOINT_OFFSET) < u64At m a.justified) := hj
        simp only [hj_s, ↓reduceIte]
        rw [holdsCheckpoint_checkpointAt_iff]
        intro i hi
        have hj' : ¬(u64At s1.mem justPtr < u64At s1.mem a.justified) := by rw [huJustOld, huJustNew]; exact hj
        simp only [hj', ↓reduceIte] at hPost1
        have hnotFin : ¬Within finPtr 40 (addr (justPtr + i)) := by
          unfold Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hJustPtrFit; unfold CHECKPOINT_BYTES at hi; omega)]
          unfold CHECKPOINT_BYTES at hi; dsimp only [justPtr, finPtr]
          unfold STORE_JUSTIFIED_CHECKPOINT_OFFSET STORE_FINALIZED_CHECKPOINT_OFFSET; omega
        change f.mem (addr (justPtr + i)) = m (addr (justPtr + i))
        rw [hf_mem, hs4_unch _ hnotFin, hs3_mem, hPost1.1, hm1]
    · by_cases hf : u64At m finPtr < u64At m a.finalized
      · have hf_s : u64At m (a.store + STORE_FINALIZED_CHECKPOINT_OFFSET) < u64At m a.finalized := hf
        simp only [hf_s, ↓reduceIte]
        rw [holdsCheckpoint_checkpointAt_iff]
        intro i hi
        have hf' : u64At s3.mem finPtr < u64At s3.mem a.finalized := by rw [huFinOld, huFinNew]; exact hf
        simp only [hf', ↓reduceIte] at hPost2
        change f.mem (addr (finPtr + i)) = m (addr (a.finalized + i))
        rw [hf_mem, hPost2.1 i hi, hFin_unch i hi]
      · have hf_s : ¬(u64At m (a.store + STORE_FINALIZED_CHECKPOINT_OFFSET) < u64At m a.finalized) := hf
        simp only [hf_s, ↓reduceIte]
        rw [holdsCheckpoint_checkpointAt_iff]
        intro i hi
        have hf' : ¬(u64At s3.mem finPtr < u64At s3.mem a.finalized) := by rw [huFinOld, huFinNew]; exact hf
        simp only [hf', ↓reduceIte] at hPost2
        change f.mem (addr (finPtr + i)) = m (addr (finPtr + i))
        rw [hf_mem, hPost2.1, hFinPtr_unch i hi]

  have hUnchanged : ∀ p, ¬spec.writable m a p → ¬spec.resourceFootprint m a p → ¬Contract.stack e p →
      (Contract.project e f evs).after p = m p := by
    intro p hnw _ _
    have hnotJ : ¬Within justPtr 40 p := fun hp => hnw (Or.inl hp)
    have hnotF : ¬Within finPtr 40 p := fun hp => hnw (Or.inr hp)
    change f.mem p = m p
    rw [hf_mem, hs4_unch p hnotF, hs3_mem, hs2_unch p hnotJ, hm1 p]

  have hAdd1F : Contract.dataBytes e false [evA1] = [] := by simp [Contract.dataBytes, evA1, dataAccessesAt]
  have hAdd1W : Contract.dataBytes e true [evA1] = [] := by simp [Contract.dataBytes, evA1, dataAccessesAt]
  have hAdd2F : Contract.dataBytes e false [evA2] = [] := by simp [Contract.dataBytes, evA2, dataAccessesAt]
  have hAdd2W : Contract.dataBytes e true [evA2] = [] := by simp [Contract.dataBytes, evA2, dataAccessesAt]
  have hRetF  : Contract.dataBytes e false [evRet] = [] := by simp [Contract.dataBytes, evRet, dataAccessesAt]
  have hRetW  : Contract.dataBytes e true [evRet] = [] := by simp [Contract.dataBytes, evRet, dataAccessesAt]

  have hReadsEq : (Contract.project e f evs).reads = expectedReads e m a := by
    change Contract.dataBytes e false evs = expectedReads e m a
    dsimp only [evs]
    rw [dataBytes_append, dataBytes_append, dataBytes_append, dataBytes_append,
      hAdd1F, hAdd2F, hRetF, List.nil_append, List.append_nil, List.append_nil]
    have hr1 : Contract.dataBytes e false evs1 =
        (if u64At m justPtr < u64At m a.justified then
          (List.range 8).map (fun j => addr a.justified + BitVec.ofNat 64 j) ++
          (List.range 8).map (fun j => addr justPtr + BitVec.ofNat 64 j) ++
          (List.range 8).map (fun j => addr a.justified + BitVec.ofNat 64 j) ++
          (List.range 8).map (fun j => addr (a.justified + 8) + BitVec.ofNat 64 j) ++
          (List.range 8).map (fun j => addr (a.justified + 16) + BitVec.ofNat 64 j) ++
          (List.range 8).map (fun j => addr (a.justified + 24) + BitVec.ofNat 64 j) ++
          (List.range 8).map (fun j => addr (a.justified + 32) + BitVec.ofNat 64 j)
        else
          (List.range 8).map (fun j => addr a.justified + BitVec.ofNat 64 j) ++
          (List.range 8).map (fun j => addr justPtr + BitVec.ofNat 64 j)).filter (pubFilter e) := by
      by_cases hj : u64At m justPtr < u64At m a.justified
      · have hj' : u64At s1.mem justPtr < u64At s1.mem a.justified := by rw [huJustOld, huJustNew]; exact hj
        simp only [hj', ↓reduceIte] at hPost1; simp only [hj, ↓reduceIte]; exact hPost1.2.1
      · have hj' : ¬(u64At s1.mem justPtr < u64At s1.mem a.justified) := by rw [huJustOld, huJustNew]; exact hj
        simp only [hj', ↓reduceIte] at hPost1; simp only [hj, ↓reduceIte]; exact hPost1.2.1
    have hr2 : Contract.dataBytes e false evs2 =
        (if u64At m finPtr < u64At m a.finalized then
          (List.range 8).map (fun j => addr a.finalized + BitVec.ofNat 64 j) ++
          (List.range 8).map (fun j => addr finPtr + BitVec.ofNat 64 j) ++
          (List.range 8).map (fun j => addr a.finalized + BitVec.ofNat 64 j) ++
          (List.range 8).map (fun j => addr (a.finalized + 8) + BitVec.ofNat 64 j) ++
          (List.range 8).map (fun j => addr (a.finalized + 16) + BitVec.ofNat 64 j) ++
          (List.range 8).map (fun j => addr (a.finalized + 24) + BitVec.ofNat 64 j) ++
          (List.range 8).map (fun j => addr (a.finalized + 32) + BitVec.ofNat 64 j)
        else
          (List.range 8).map (fun j => addr a.finalized + BitVec.ofNat 64 j) ++
          (List.range 8).map (fun j => addr finPtr + BitVec.ofNat 64 j)).filter (pubFilter e) := by
      by_cases hf : u64At m finPtr < u64At m a.finalized
      · have hf' : u64At s3.mem finPtr < u64At s3.mem a.finalized := by rw [huFinOld, huFinNew]; exact hf
        simp only [hf', ↓reduceIte] at hPost2; simp only [hf, ↓reduceIte]; exact hPost2.2.1
      · have hf' : ¬(u64At s3.mem finPtr < u64At s3.mem a.finalized) := by rw [huFinOld, huFinNew]; exact hf
        simp only [hf', ↓reduceIte] at hPost2; simp only [hf, ↓reduceIte]; exact hPost2.2.1
    rw [hr1, hr2, ← List.filter_append]
    rfl

  have hWritesEq : (Contract.project e f evs).writes = expectedWrites e m a := by
    change Contract.dataBytes e true evs = expectedWrites e m a
    dsimp only [evs]
    rw [dataBytes_append, dataBytes_append, dataBytes_append, dataBytes_append,
      hAdd1W, hAdd2W, hRetW, List.nil_append, List.append_nil, List.append_nil]
    have hw1 : Contract.dataBytes e true evs1 =
        (if u64At m justPtr < u64At m a.justified then
          (List.range 8).map (fun j => addr justPtr + BitVec.ofNat 64 j) ++
          (List.range 8).map (fun j => addr (justPtr + 8) + BitVec.ofNat 64 j) ++
          (List.range 8).map (fun j => addr (justPtr + 16) + BitVec.ofNat 64 j) ++
          (List.range 8).map (fun j => addr (justPtr + 24) + BitVec.ofNat 64 j) ++
          (List.range 8).map (fun j => addr (justPtr + 32) + BitVec.ofNat 64 j)
        else []).filter (pubFilter e) := by
      by_cases hj : u64At m justPtr < u64At m a.justified
      · have hj' : u64At s1.mem justPtr < u64At s1.mem a.justified := by rw [huJustOld, huJustNew]; exact hj
        simp only [hj', ↓reduceIte] at hPost1; simp only [hj, ↓reduceIte]; exact hPost1.2.2.1
      · have hj' : ¬(u64At s1.mem justPtr < u64At s1.mem a.justified) := by rw [huJustOld, huJustNew]; exact hj
        simp only [hj', ↓reduceIte] at hPost1; simp only [hj, ↓reduceIte, hPost1.2.2.1]; rfl
    have hw2 : Contract.dataBytes e true evs2 =
        (if u64At m finPtr < u64At m a.finalized then
          (List.range 8).map (fun j => addr finPtr + BitVec.ofNat 64 j) ++
          (List.range 8).map (fun j => addr (finPtr + 8) + BitVec.ofNat 64 j) ++
          (List.range 8).map (fun j => addr (finPtr + 16) + BitVec.ofNat 64 j) ++
          (List.range 8).map (fun j => addr (finPtr + 24) + BitVec.ofNat 64 j) ++
          (List.range 8).map (fun j => addr (finPtr + 32) + BitVec.ofNat 64 j)
        else []).filter (pubFilter e) := by
      by_cases hf : u64At m finPtr < u64At m a.finalized
      · have hf' : u64At s3.mem finPtr < u64At s3.mem a.finalized := by rw [huFinOld, huFinNew]; exact hf
        simp only [hf', ↓reduceIte] at hPost2; simp only [hf, ↓reduceIte]; exact hPost2.2.2.1
      · have hf' : ¬(u64At s3.mem finPtr < u64At s3.mem a.finalized) := by rw [huFinOld, huFinNew]; exact hf
        simp only [hf', ↓reduceIte] at hPost2; simp only [hf, ↓reduceIte, hPost2.2.2.1]; rfl
    rw [hw1, hw2, ← List.filter_append]
    rfl

  have hCallsEq : (Contract.project e f evs).calls = [] := by
    change Contract.calls e evs = []
    dsimp only [evs]
    rw [calls_append, calls_append, calls_append, calls_append]
    have hc1 : Contract.calls e evs1 = [] := by
      by_cases hj : u64At s1.mem justPtr < u64At s1.mem a.justified
      · simp only [hj, ↓reduceIte] at hPost1; exact hPost1.2.2.2.1
      · simp only [hj, ↓reduceIte] at hPost1; exact hPost1.2.2.2.1
    have hc2 : Contract.calls e evs2 = [] := by
      by_cases hf : u64At s3.mem finPtr < u64At s3.mem a.finalized
      · simp only [hf, ↓reduceIte] at hPost2; exact hPost2.2.2.2.1
      · simp only [hf, ↓reduceIte] at hPost2; exact hPost2.2.2.2.1
    have hcA1 : Contract.calls e [evA1] = [] := rfl
    have hcA2 : Contract.calls e [evA2] = [] := rfl
    have hcRet : Contract.calls e [evRet] = [] := rfl
    rw [hcA1, hc1, hcA2, hc2, hcRet]; rfl

  have hStepsEq : (Contract.project e f evs).steps = expectedSteps m a := by
    have hl1 : evs1.length = if u64At m justPtr < u64At m a.justified then 13 else 3 := by
      by_cases hj : u64At m justPtr < u64At m a.justified
      · have hj' : u64At s1.mem justPtr < u64At s1.mem a.justified := by rw [huJustOld, huJustNew]; exact hj
        simp only [hj', ↓reduceIte] at hPost1; simp only [hj, ↓reduceIte]; exact hPost1.2.2.2.2
      · have hj' : ¬(u64At s1.mem justPtr < u64At s1.mem a.justified) := by rw [huJustOld, huJustNew]; exact hj
        simp only [hj', ↓reduceIte] at hPost1; simp only [hj, ↓reduceIte]; exact hPost1.2.2.2.2
    have hl2 : evs2.length = if u64At m finPtr < u64At m a.finalized then 13 else 3 := by
      by_cases hf : u64At m finPtr < u64At m a.finalized
      · have hf' : u64At s3.mem finPtr < u64At s3.mem a.finalized := by rw [huFinOld, huFinNew]; exact hf
        simp only [hf', ↓reduceIte] at hPost2; simp only [hf, ↓reduceIte]; exact hPost2.2.2.2.2
      · have hf' : ¬(u64At s3.mem finPtr < u64At s3.mem a.finalized) := by rw [huFinOld, huFinNew]; exact hf
        simp only [hf', ↓reduceIte] at hPost2; simp only [hf, ↓reduceIte]; exact hPost2.2.2.2.2
    dsimp only [justPtr, finPtr] at hl1 hl2
    simp only [Contract.project, evs, List.length_append, List.length_cons, List.length_nil, hl1, hl2, expectedSteps]
    split <;> split <;> omega

  have hStackZero : (Contract.project e f evs).stack = 0 := by
    change Contract.stackUse e evs = 0
    apply stackUse_eq_zero_of_sp
    intro ev hev
    simp only [evs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with (((rfl | hev1) | rfl) | hev2) | rfl
    · rfl
    · rw [hs2_sp ev hev1, hs1_2]; rfl
    · dsimp only [evA2]; rw [hs2_2]; rfl
    · rw [hs4_sp ev hev2, hs3_2]; rfl
    · dsimp only [evRet]; rw [hs4_2]; rfl

  have hWithinAdd : ∀ base off (hfit : Fits base 40) (ho : off + 8 ≤ 40) {p},
      p ∈ (List.range 8).map (fun j => addr (base + off) + BitVec.ofNat 64 j) → Within base 40 p := by
    intro base off hfit ho p hp
    rcases List.mem_map.mp hp with ⟨j, hj, rfl⟩
    have hj8 : j < 8 := List.mem_range.mp hj
    rw [addr_add_nat (base + off) j (by unfold Fits at hfit; omega)]
    have hlt : base + off + j < 2 ^ 64 := by unfold Fits at hfit; omega
    exact ⟨by rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega,
           by rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega⟩

  have hReadsPerm : ∀ p ∈ (Contract.project e f evs).reads,
      spec.readable m a p ∨ spec.writable m a p ∨ spec.resourceFootprint m a p := by
    intro p hp
    rw [hReadsEq] at hp
    dsimp only [expectedReads] at hp
    have hmem := (List.mem_filter.mp hp).1
    rcases List.mem_append.mp hmem with h1 | h2
    · left
      split at h1
      · rcases List.mem_append.mp h1 with h1 | h1
        · rcases List.mem_append.mp h1 with h1 | h1
          · rcases List.mem_append.mp h1 with h1 | h1
            · rcases List.mem_append.mp h1 with h1 | h1
              · rcases List.mem_append.mp h1 with h1 | h1
                · rcases List.mem_append.mp h1 with h1 | h1
                  · exact Or.inr (Or.inr (Or.inl (hWithinAdd a.justified 0 hJustFit (by decide) (by simpa using h1))))
                  · exact Or.inl (hWithinAdd justPtr 0 hJustPtrFit (by decide) (by simpa using h1))
                · exact Or.inr (Or.inr (Or.inl (hWithinAdd a.justified 0 hJustFit (by decide) (by simpa using h1))))
              · exact Or.inr (Or.inr (Or.inl (hWithinAdd a.justified 8 hJustFit (by decide) h1)))
            · exact Or.inr (Or.inr (Or.inl (hWithinAdd a.justified 16 hJustFit (by decide) h1)))
          · exact Or.inr (Or.inr (Or.inl (hWithinAdd a.justified 24 hJustFit (by decide) h1)))
        · exact Or.inr (Or.inr (Or.inl (hWithinAdd a.justified 32 hJustFit (by decide) h1)))
      · rcases List.mem_append.mp h1 with h1 | h1
        · exact Or.inr (Or.inr (Or.inl (hWithinAdd a.justified 0 hJustFit (by decide) (by simpa using h1))))
        · exact Or.inl (hWithinAdd justPtr 0 hJustPtrFit (by decide) (by simpa using h1))
    · left
      split at h2
      · rcases List.mem_append.mp h2 with h2 | h2
        · rcases List.mem_append.mp h2 with h2 | h2
          · rcases List.mem_append.mp h2 with h2 | h2
            · rcases List.mem_append.mp h2 with h2 | h2
              · rcases List.mem_append.mp h2 with h2 | h2
                · rcases List.mem_append.mp h2 with h2 | h2
                  · exact Or.inr (Or.inr (Or.inr (hWithinAdd a.finalized 0 hFinFit (by decide) (by simpa using h2))))
                  · exact Or.inr (Or.inl (hWithinAdd finPtr 0 hFinPtrFit (by decide) (by simpa using h2)))
                · exact Or.inr (Or.inr (Or.inr (hWithinAdd a.finalized 0 hFinFit (by decide) (by simpa using h2))))
              · exact Or.inr (Or.inr (Or.inr (hWithinAdd a.finalized 8 hFinFit (by decide) h2)))
            · exact Or.inr (Or.inr (Or.inr (hWithinAdd a.finalized 16 hFinFit (by decide) h2)))
          · exact Or.inr (Or.inr (Or.inr (hWithinAdd a.finalized 24 hFinFit (by decide) h2)))
        · exact Or.inr (Or.inr (Or.inr (hWithinAdd a.finalized 32 hFinFit (by decide) h2)))
      · rcases List.mem_append.mp h2 with h2 | h2
        · exact Or.inr (Or.inr (Or.inr (hWithinAdd a.finalized 0 hFinFit (by decide) (by simpa using h2))))
        · exact Or.inr (Or.inl (hWithinAdd finPtr 0 hFinPtrFit (by decide) (by simpa using h2)))

  have hWritesPerm : ∀ p ∈ (Contract.project e f evs).writes, spec.writable m a p := by
    intro p hp
    rw [hWritesEq] at hp
    dsimp only [expectedWrites] at hp
    have hmem := (List.mem_filter.mp hp).1
    rcases List.mem_append.mp hmem with h1 | h2
    · left
      split at h1
      · rcases List.mem_append.mp h1 with h1 | h1
        · rcases List.mem_append.mp h1 with h1 | h1
          · rcases List.mem_append.mp h1 with h1 | h1
            · rcases List.mem_append.mp h1 with h1 | h1
              · exact hWithinAdd justPtr 0 hJustPtrFit (by decide) (by simpa using h1)
              · exact hWithinAdd justPtr 8 hJustPtrFit (by decide) h1
            · exact hWithinAdd justPtr 16 hJustPtrFit (by decide) h1
          · exact hWithinAdd justPtr 24 hJustPtrFit (by decide) h1
        · exact hWithinAdd justPtr 32 hJustPtrFit (by decide) h1
      · cases h1
    · right
      split at h2
      · rcases List.mem_append.mp h2 with h2 | h2
        · rcases List.mem_append.mp h2 with h2 | h2
          · rcases List.mem_append.mp h2 with h2 | h2
            · rcases List.mem_append.mp h2 with h2 | h2
              · exact hWithinAdd finPtr 0 hFinPtrFit (by decide) (by simpa using h2)
              · exact hWithinAdd finPtr 8 hFinPtrFit (by decide) h2
            · exact hWithinAdd finPtr 16 hFinPtrFit (by decide) h2
          · exact hWithinAdd finPtr 24 hFinPtrFit (by decide) h2
        · exact hWithinAdd finPtr 32 hFinPtrFit (by decide) h2
      · cases h2

  refine ⟨mf, f, evs, hWalk, ?_, hRet, hReadsEq, hWritesEq, hCallsEq, rfl, hStepsEq⟩
  exact
    { result := hResult
      writes := fun p hp => Or.inl (hWritesPerm p hp)
      reads := hReadsPerm
      unchanged := hUnchanged
      rollback := fun _ _ hf => False.elim hf
      noFailedEffects := fun _ => rfl
      calls := fun c hc => by rw [hCallsEq] at hc; cases hc
      stack := by rw [hStackZero]; exact Nat.zero_le _
      steps := by
        rw [hStepsEq]
        dsimp only [expectedSteps, stepBound]
        split <;> split <;> omega
      effects := rfl }

/-! ## Contract Theorems (`equal`, `publicTrace`, `nonVacuity`) -/

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a hent ⟨himg, hadm⟩
  obtain ⟨mf, f, evs, hwalk, hguar, hret, _⟩ := eval_fn e m a hent himg hadm
  have hwalk' : e.execRun e.sail e.cpu mf f evs := by
    rw [himg.2.2.2.2.2.2]; exact hwalk
  refine ⟨⟨⟨mf, f⟩, Contract.project e f evs, evs, hwalk', rfl⟩, ?_⟩
  rintro ⟨mf', f'⟩ run' ⟨evs', hwalk'', rfl⟩
  have hwalk''_w : SailWalk e.canRead e.sail e.cpu mf' f' evs' := by
    rw [← himg.2.2.2.2.2.2]; exact hwalk''
  obtain ⟨rfl, rfl, rfl⟩ := SailWalk.unique hwalk hwalk''_w
  exact ⟨hguar, hret⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent₁ hent₂ ⟨himg₁, hadm₁⟩ ⟨himg₂, hadm₂⟩ hpub hnonsec hex1 hex2
  change Env at e₁ e₂
  change Final at f₁ f₂
  obtain ⟨mf1, f1', evs1, hw1, _, _, hR1, hW1, hC1, hE1, hS1⟩ := eval_fn e₁ m₁ a hent₁ himg₁ hadm₁
  obtain ⟨mf2, f2', evs2, hw2, _, _, hR2, hW2, hC2, hE2, hS2⟩ := eval_fn e₂ m₂ a hent₂ himg₂ hadm₂
  rcases hex1 with ⟨evs1', hw1', hp1'⟩
  rcases hex2 with ⟨evs2', hw2', hp2'⟩
  have hw1'_w : SailWalk e₁.canRead e₁.sail e₁.cpu f₁.sail f₁.cpu evs1' := by
    rw [← himg₁.2.2.2.2.2.2]; exact hw1'
  have hw2'_w : SailWalk e₂.canRead e₂.sail e₂.cpu f₂.sail f₂.cpu evs2' := by
    rw [← himg₂.2.2.2.2.2.2]; exact hw2'
  obtain ⟨_, hfc1, rfl⟩ := SailWalk.unique hw1 hw1'_w
  obtain ⟨_, hfc2, rfl⟩ := SailWalk.unique hw2 hw2'_w
  rw [hp1', hp2', ← hfc1, ← hfc2, hR1, hR2, hW1, hW2, hC1, hC2, hE1, hE2, hS1, hS2]
  unfold expectedReads expectedWrites expectedSteps
  rw [pubFilter_eq hpub]
  rcases hent₁ with ⟨_, hStoreFit, _, hJustFit, _, hFinFit, _, _⟩
  have heq_jold : u64At m₁ (a.store + STORE_JUSTIFIED_CHECKPOINT_OFFSET) =
      u64At m₂ (a.store + STORE_JUSTIFIED_CHECKPOINT_OFFSET) :=
    readLE_congr_mem m₁ m₂ (a.store + STORE_JUSTIFIED_CHECKPOINT_OFFSET) 8 0 fun j hj => by
      have hp : spec.readable m₁ a (addr (a.store + STORE_JUSTIFIED_CHECKPOINT_OFFSET + j)) :=
        Or.inl ⟨by rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits STORE_FIXED STORE_CONFIG_OFFSET CONFIG_SIZE at hStoreFit; unfold STORE_JUSTIFIED_CHECKPOINT_OFFSET; omega)]; omega,
          by rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits STORE_FIXED STORE_CONFIG_OFFSET CONFIG_SIZE at hStoreFit; unfold STORE_JUSTIFIED_CHECKPOINT_OFFSET; omega)]; unfold CHECKPOINT_BYTES; omega⟩
      simpa using hnonsec _ hp (fun h => h)
  have heq_jnew : u64At m₁ a.justified = u64At m₂ a.justified :=
    readLE_congr_mem m₁ m₂ a.justified 8 0 fun j hj => by
      have hp : spec.readable m₁ a (addr (a.justified + j)) :=
        Or.inr (Or.inr (Or.inl ⟨by rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits CHECKPOINT_BYTES at hJustFit; omega)]; omega,
          by rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits CHECKPOINT_BYTES at hJustFit; omega)]; unfold CHECKPOINT_BYTES; omega⟩))
      simpa using hnonsec _ hp (fun h => h)
  have heq_fold : u64At m₁ (a.store + STORE_FINALIZED_CHECKPOINT_OFFSET) =
      u64At m₂ (a.store + STORE_FINALIZED_CHECKPOINT_OFFSET) :=
    readLE_congr_mem m₁ m₂ (a.store + STORE_FINALIZED_CHECKPOINT_OFFSET) 8 0 fun j hj => by
      have hp : spec.readable m₁ a (addr (a.store + STORE_FINALIZED_CHECKPOINT_OFFSET + j)) :=
        Or.inr (Or.inl ⟨by rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits STORE_FIXED STORE_CONFIG_OFFSET CONFIG_SIZE at hStoreFit; unfold STORE_FINALIZED_CHECKPOINT_OFFSET; omega)]; omega,
          by rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits STORE_FIXED STORE_CONFIG_OFFSET CONFIG_SIZE at hStoreFit; unfold STORE_FINALIZED_CHECKPOINT_OFFSET; omega)]; unfold CHECKPOINT_BYTES; omega⟩)
      simpa using hnonsec _ hp (fun h => h)
  have heq_fnew : u64At m₁ a.finalized = u64At m₂ a.finalized :=
    readLE_congr_mem m₁ m₂ a.finalized 8 0 fun j hj => by
      have hp : spec.readable m₁ a (addr (a.finalized + j)) :=
        Or.inr (Or.inr (Or.inr ⟨by rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits CHECKPOINT_BYTES at hFinFit; omega)]; omega,
          by rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits CHECKPOINT_BYTES at hFinFit; omega)]; unfold CHECKPOINT_BYTES; omega⟩))
      simpa using hnonsec _ hp (fun h => h)
  simp only [heq_jold, heq_jnew, heq_fold, heq_fnew, and_self]

namespace Witness

private def wBase : Addr := 0x80001000#64
private def wSp : Addr := 0x80040000#64
private def wArgs : Args := ⟨0x80010000, 0x80020000, 0x80028000⟩

private def wCanRead : Addr → Nat → Bool := fun a n =>
  decide ((0x80001000 ≤ a.toNat ∧ a.toNat + n ≤ 0x80001074) ∨
    (0x80010000 + 24 ≤ a.toNat ∧ a.toNat + n ≤ 0x80010000 + 104) ∨
    (0x80020000 ≤ a.toNat ∧ a.toNat + n ≤ 0x80020000 + 40) ∨
    (0x80028000 ≤ a.toNat ∧ a.toNat + n ≤ 0x80028000 + 40))

private def wCanWrite : Addr → Nat → Bool := fun a n =>
  decide (0x80010000 + 24 ≤ a.toNat ∧ a.toNat + n ≤ 0x80010000 + 104)

private def wCodeBytes : List (Nat × BitVec 8) :=
  (List.range 114).map fun i => (0x80001000 + i, linkedByte i)

private def wZeroRange (base len : Nat) : List (Nat × BitVec 8) :=
  (List.range len).map fun i => (base + i, 0#8)

private def wEntries : List (Nat × BitVec 8) :=
  wCodeBytes ++ wZeroRange 0x80001072 2 ++
    wZeroRange (0x80010000 + 24) 80 ++
    wZeroRange 0x80020000 40 ++
    wZeroRange 0x80028000 40

private def wInitMem : Std.ExtHashMap Nat (BitVec 8) :=
  Std.ExtHashMap.ofList wEntries

private def wRefMem : Lantern.Reference.Memory := fun p =>
  if 0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001072 then
    linkedByte (p.toNat - 0x80001000)
  else
    0#8

private theorem pairwise_map_range (base len : Nat) (f : Nat → BitVec 8) :
    ((List.range len).map fun i => (base + i, f i)).Pairwise (fun x y => (x.1 == y.1) = false) := by
  rw [List.pairwise_map]
  have hnodup : (List.range len).Pairwise (fun i j => i < j) := by
    induction len with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.pairwise_append]
      exact ⟨ih, by simp, fun a ha b hb => by simp at ha hb; omega⟩
  exact hnodup.imp fun h => beq_false_of_ne (by omega)

private theorem wEntries_nodup : wEntries.Pairwise (fun x y => (x.1 == y.1) = false) := by
  dsimp only [wEntries, wCodeBytes, wZeroRange]
  refine List.pairwise_append.mpr ⟨List.pairwise_append.mpr ⟨List.pairwise_append.mpr ⟨List.pairwise_append.mpr ⟨?_, ?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩
  · exact pairwise_map_range 0x80001000 114 linkedByte
  · exact pairwise_map_range 0x80001072 2 (fun _ => 0#8)
  · intro a ha b hb
    simp only [List.mem_map, List.mem_range] at ha hb
    rcases ha with ⟨i, hi, rfl⟩; rcases hb with ⟨j, hj, rfl⟩
    exact beq_false_of_ne (by omega)
  · exact pairwise_map_range (0x80010000 + 24) 80 (fun _ => 0#8)
  · intro a ha b hb
    simp only [List.mem_append, List.mem_map, List.mem_range] at ha hb
    rcases hb with ⟨j, hj, rfl⟩
    rcases ha with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ <;> exact beq_false_of_ne (by omega)
  · exact pairwise_map_range 0x80020000 40 (fun _ => 0#8)
  · intro a ha b hb
    simp only [List.mem_append, List.mem_map, List.mem_range] at ha hb
    rcases hb with ⟨j, hj, rfl⟩
    rcases ha with (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩ <;> exact beq_false_of_ne (by omega)
  · exact pairwise_map_range 0x80028000 40 (fun _ => 0#8)
  · intro a ha b hb
    simp only [List.mem_append, List.mem_map, List.mem_range] at ha hb
    rcases hb with ⟨j, hj, rfl⟩
    rcases ha with ((⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩ <;> exact beq_false_of_ne (by omega)

private theorem wInitMem_get : RAMAgrees wCanRead wRefMem (scalarStateInit wBase (fun r =>
    if r = 0#5 then 0#64
    else if r = 1#5 then 0x80002000#64
    else if r = 2#5 then wSp
    else if r = 10#5 then addr wArgs.store
    else if r = 11#5 then addr wArgs.justified
    else if r = 12#5 then addr wArgs.finalized
    else 0#64) wInitMem) := by
  intro p hp
  have hget : (scalarStateInit wBase (fun r =>
      if r = 0#5 then 0#64
      else if r = 1#5 then 0x80002000#64
      else if r = 2#5 then wSp
      else if r = 10#5 then addr wArgs.store
      else if r = 11#5 then addr wArgs.justified
      else if r = 12#5 then addr wArgs.finalized
      else 0#64) wInitMem).mem.get? p.toNat = wInitMem[p.toNat]? := rfl
  rw [hget]
  simp only [wCanRead, decide_eq_true_eq] at hp
  rcases hp with hCode | hStore | hJust | hFin
  · by_cases hlt : p.toNat < 0x80001072
    · have hmem : (p.toNat, wRefMem p) ∈ wEntries := by
        refine List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl ?_)))))
        refine List.mem_append.mpr (Or.inl ?_)
        refine List.mem_map.mpr ⟨p.toNat - 0x80001000, List.mem_range.mpr (by omega), ?_⟩
        refine Prod.ext (by omega) ?_
        dsimp only [wRefMem]
        simp only [hCode.1, hlt, and_self, ↓reduceIte]
      exact Std.ExtHashMap.getElem?_ofList_of_mem (beq_self_eq_true p.toNat) wEntries_nodup hmem
    · have hmem : (p.toNat, wRefMem p) ∈ wEntries := by
        refine List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl ?_)))))
        refine List.mem_append.mpr (Or.inr ?_)
        refine List.mem_map.mpr ⟨p.toNat - 0x80001072, List.mem_range.mpr (by omega), ?_⟩
        refine Prod.ext (by omega) ?_
        dsimp only [wRefMem]
        simp only [show ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001072) by omega, ↓reduceIte]
      exact Std.ExtHashMap.getElem?_ofList_of_mem (beq_self_eq_true p.toNat) wEntries_nodup hmem
  · have hmem : (p.toNat, wRefMem p) ∈ wEntries := by
      refine List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr ?_)))))
      refine List.mem_map.mpr ⟨p.toNat - (0x80010000 + 24), List.mem_range.mpr (by omega), ?_⟩
      refine Prod.ext (by omega) ?_
      dsimp only [wRefMem]; simp only [show ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001072) by omega, ↓reduceIte]
    exact Std.ExtHashMap.getElem?_ofList_of_mem (beq_self_eq_true p.toNat) wEntries_nodup hmem
  · have hmem : (p.toNat, wRefMem p) ∈ wEntries := by
      refine List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr ?_)))
      refine List.mem_map.mpr ⟨p.toNat - 0x80020000, List.mem_range.mpr (by omega), ?_⟩
      refine Prod.ext (by omega) ?_
      dsimp only [wRefMem]; simp only [show ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001072) by omega, ↓reduceIte]
    exact Std.ExtHashMap.getElem?_ofList_of_mem (beq_self_eq_true p.toNat) wEntries_nodup hmem
  · have hmem : (p.toNat, wRefMem p) ∈ wEntries := by
      refine List.mem_append.mpr (Or.inr ?_)
      refine List.mem_map.mpr ⟨p.toNat - 0x80028000, List.mem_range.mpr (by omega), ?_⟩
      refine Prod.ext (by omega) ?_
      dsimp only [wRefMem]; simp only [show ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001072) by omega, ↓reduceIte]
    exact Std.ExtHashMap.getElem?_ofList_of_mem (beq_self_eq_true p.toNat) wEntries_nodup hmem

private def wRegs : Reg → Addr
  | 1#5  => 0x80002000#64
  | 2#5  => wSp
  | 10#5 => addr wArgs.store
  | 11#5 => addr wArgs.justified
  | 12#5 => addr wArgs.finalized
  | _    => 0#64

private def wCpu : CPU :=
  { pc := wBase, regs := wRegs, mem := wRefMem }

private def wSail : SailMachine :=
  scalarStateInit wCpu.pc wCpu.reg wInitMem

private def wEnv : Env :=
  { sail := wSail
    cpu := wCpu
    base := wBase
    textBytes := textBytes
    entryOffset := 0
    bound := 0
    calleeName := fun _ => ""
    view := StateAgrees wCanRead wSail wCpu
    board := ScalarBoard wSail ∧ ∀ q, wCanRead q 1 = true → RAMWindow q 1
    placed := CodePlaced wBase wCpu.mem
    imageRead := ∀ q, Within wBase.toNat fetchTextBytes q → wCanRead q 1 = true
    canRead := wCanRead
    canWrite := wCanWrite
    execRun := SailWalk wCanRead }

end Witness

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  have hwSail_board : ScalarBoard Witness.wSail :=
    scalarStateInit_board Witness.wCpu.pc Witness.wCpu.reg Witness.wInitMem
  have hwSail_regs : RegistersAgree Witness.wSail Witness.wCpu :=
    scalarStateInit_regsAgree Witness.wCpu Witness.wInitMem
  refine ⟨Witness.wEnv, Witness.wRefMem, Witness.wArgs, ?_, ?_⟩
  · refine ⟨by decide, by simp [Fits, STORE_FIXED, STORE_CONFIG_OFFSET, CONFIG_SIZE, Witness.wArgs],
      by decide, by simp [Fits, CHECKPOINT_BYTES, Witness.wArgs],
      by decide, by simp [Fits, CHECKPOINT_BYTES, Witness.wArgs],
      by simp [Apart, Witness.wArgs, STORE_JUSTIFIED_CHECKPOINT_OFFSET, CHECKPOINT_BYTES],
      by simp [Apart, Witness.wArgs, STORE_JUSTIFIED_CHECKPOINT_OFFSET, CHECKPOINT_BYTES]⟩
  · refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
    refine
      { board := ⟨hwSail_board, fun q hq => by
          simp only [Witness.wCanRead, decide_eq_true_eq] at hq
          unfold RAMWindow; omega⟩
        view := ⟨hwSail_regs, Witness.wInitMem_get⟩
        placed := ⟨⟨by decide, by decide⟩, by decide, fun i hi => by
          change Witness.wRefMem (Witness.wBase + BitVec.ofNat 64 i) = linkedByte i
          have hhi : i < 114 := hi
          have hnat : (Witness.wBase + BitVec.ofNat 64 i).toNat = 0x80001000 + i := by
            simp only [Witness.wBase, BitVec.toNat_add, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by decide : 0x80001000 < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : 0x80001000 + i < 2 ^ 64)]
          dsimp only [Witness.wRefMem]
          rw [hnat]; simp only [show 0x80001000 ≤ 0x80001000 + i by omega, show 0x80001000 + i < 0x80001072 by omega, and_self, ↓reduceIte]
          simp⟩
        imageRead := fun q hq => by
          simp only [Within, Witness.wBase, fetchTextBytes,
            show (0x80001000#64 : Addr).toNat = 0x80001000 from by decide] at hq
          simp only [Witness.wCanRead, decide_eq_true_eq]; omega
        memory := fun _ => rfl
        pc := rfl
        argCount := by decide
        argRegs := fun i hi => by
          match i with
          | 0 => rfl
          | 1 => rfl
          | 2 => rfl
          | n + 3 => exfalso; revert hi; simp [argsList, Lantern.Reference.UpdateCheckpoints.argsList]
        argFit := fun x hx => by
          simp only [argsList, Lantern.Reference.UpdateCheckpoints.argsList, Witness.wArgs, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl <;> decide
        spAligned := by decide
        stackBound := rfl
        stackRAM := by decide
        raEven := by decide
        stackApart := fun p hp => by
          simp only [Contract.stack, Witness.wEnv, Witness.wCpu, Witness.wRegs, CPU.reg, Witness.wSp] at hp
          omega
        dataApart := fun p hw hi => by
          change Within (Witness.wArgs.store + STORE_JUSTIFIED_CHECKPOINT_OFFSET) CHECKPOINT_BYTES p ∨
            Within (Witness.wArgs.store + STORE_FINALIZED_CHECKPOINT_OFFSET) CHECKPOINT_BYTES p at hw
          simp only [Within, Contract.image, Witness.wEnv, Witness.wBase, Witness.wArgs, textBytes,
            STORE_JUSTIFIED_CHECKPOINT_OFFSET, STORE_FINALIZED_CHECKPOINT_OFFSET, CHECKPOINT_BYTES,
            show (0x80001000#64 : Addr).toNat = 0x80001000 from by decide] at hw hi
          omega
        stackPerm := fun p hp => by
          simp only [Contract.stack, Witness.wEnv, Witness.wCpu, Witness.wRegs, CPU.reg, Witness.wSp] at hp
          omega
        readPerm := fun p hp => by
          change Within (Witness.wArgs.store + STORE_JUSTIFIED_CHECKPOINT_OFFSET) CHECKPOINT_BYTES p ∨
            Within (Witness.wArgs.store + STORE_FINALIZED_CHECKPOINT_OFFSET) CHECKPOINT_BYTES p ∨
            Within Witness.wArgs.justified CHECKPOINT_BYTES p ∨
            Within Witness.wArgs.finalized CHECKPOINT_BYTES p at hp
          simp only [Within, Witness.wArgs, STORE_JUSTIFIED_CHECKPOINT_OFFSET,
            STORE_FINALIZED_CHECKPOINT_OFFSET, CHECKPOINT_BYTES] at hp
          change Witness.wCanRead p 1 = true
          simp only [Witness.wCanRead, decide_eq_true_eq]; omega
        writePerm := fun p hp => by
          change Within (Witness.wArgs.store + STORE_JUSTIFIED_CHECKPOINT_OFFSET) CHECKPOINT_BYTES p ∨
            Within (Witness.wArgs.store + STORE_FINALIZED_CHECKPOINT_OFFSET) CHECKPOINT_BYTES p at hp
          simp only [Within, Witness.wArgs, STORE_JUSTIFIED_CHECKPOINT_OFFSET,
            STORE_FINALIZED_CHECKPOINT_OFFSET, CHECKPOINT_BYTES] at hp
          change Witness.wCanRead p 1 = true ∧ Witness.wCanWrite p 1 = true
          simp only [Witness.wCanRead, Witness.wCanWrite, decide_eq_true_eq]; omega }

end Lantern.RISCV64.lantern_update_checkpoints
end

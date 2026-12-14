import LanternModels.RISCV64
import LanternModels.RISCV64.lantern_get_max_payload_gas_limitImage
import LanternReference.GetMaxPayloadGasLimit
import LanternProofs.RISCV64.Contract
import LanternProofs.RISCV64.Helpers
import LanternProofs.RISCV64.SailDataHelpers

/-!
Built-code verification for `lantern_get_max_payload_gas_limit` on RISC-V (`RV64GC`).

Proves `spec.Equal .riscv64 stepBound machine`, `return_limit`,
`spec.PublicTrace machine`, and `nonVacuity` over the pinned Sail RISC-V
machine against `Lantern.Models.RISCV64.lantern_get_max_payload_gas_limit`.
-/

noncomputable section

namespace Lantern.RISCV64.lantern_get_max_payload_gas_limit

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models
open Lantern.Models.RISCV64
open Lantern.Models.RISCV64.lantern_get_max_payload_gas_limit
open Lantern.Reference
open Lantern.Reference.GetMaxPayloadGasLimit
open Lantern.Contract
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

/-! ## Raw Linked Image and Relocations -/

def rawBytes : Preset → ByteArray
  | .mainnet => bytes0
  | .minimal => bytes1

def linkedByte (p : Preset) (i : Nat) : BitVec 8 :=
  let bs := rawBytes p
  let raw : UInt8 := if h : i < bs.size then bs[i] else 0
  let patched : UInt8 :=
    match i with
    | 0x1b => 0x0c
    | 0x1d => 0x02
    | 0x36 => 0xe5
    | 0x37 => 0xf3
    | 0x3c => 0x91
    | 0x3d => 0xcf
    | 0x46 => 0x11
    | 0x47 => 0xc3
    | 0x4d => 0x69
    | _ => raw
  BitVec.ofNat 8 patched.toNat

private def lHalf (p : Preset) (off : Nat) : BitVec 16 :=
  (linkedByte p (off + 1)).append (linkedByte p off)

private def lWord (p : Preset) (off : Nat) : BitVec 32 :=
  (((linkedByte p (off + 3)).append (linkedByte p (off + 2))).append
    (linkedByte p (off + 1))).append (linkedByte p off)

private theorem linkedByte_val_00 (p : Preset) :
    linkedByte p 0 = 0x03#8 ∧ linkedByte p 1 = 0x38#8 ∧
    linkedByte p 2 = 0x85#8 ∧ linkedByte p 3 = 0x10#8 := by cases p <;> decide
private theorem linkedByte_val_04 (p : Preset) :
    linkedByte p 4 = 0x2a#8 ∧ linkedByte p 5 = 0x98#8 := by cases p <;> decide
private theorem linkedByte_val_06_main :
    linkedByte .mainnet 6 = 0x93#8 ∧ linkedByte .mainnet 7 = 0x08#8 ∧
    linkedByte .mainnet 8 = 0x00#8 ∧ linkedByte .mainnet 9 = 0x24#8 := by decide
private theorem linkedByte_val_06_min :
    linkedByte .minimal 6 = 0x93#8 ∧ linkedByte .minimal 7 = 0x08#8 ∧
    linkedByte .minimal 8 = 0x80#8 ∧ linkedByte .minimal 9 = 0x14#8 := by decide
private theorem linkedByte_val_0a (p : Preset) :
    linkedByte p 10 = 0xb3#8 ∧ linkedByte p 11 = 0x88#8 ∧
    linkedByte p 12 = 0x15#8 ∧ linkedByte p 13 = 0x03#8 := by cases p <;> decide
private theorem linkedByte_val_0e (p : Preset) :
    linkedByte p 14 = 0x33#8 ∧ linkedByte p 15 = 0x06#8 ∧
    linkedByte p 16 = 0x18#8 ∧ linkedByte p 17 = 0x01#8 := by cases p <;> decide
private theorem linkedByte_val_12 (p : Preset) :
    linkedByte p 18 = 0x83#8 ∧ linkedByte p 19 = 0x36#8 ∧
    linkedByte p 20 = 0x86#8 ∧ linkedByte p 21 = 0x11#8 := by cases p <;> decide
private theorem linkedByte_val_16 (p : Preset) :
    linkedByte p 22 = 0x38#8 ∧ linkedByte p 23 = 0x6a#8 := by cases p <;> decide
private theorem linkedByte_val_18 (p : Preset) :
    linkedByte p 24 = 0xfd#8 ∧ linkedByte p 25 = 0x57#8 := by cases p <;> decide
private theorem linkedByte_val_1a (p : Preset) :
    linkedByte p 26 = 0x63#8 ∧ linkedByte p 27 = 0x0c#8 ∧
    linkedByte p 28 = 0xf7#8 ∧ linkedByte p 29 = 0x02#8 := by cases p <;> decide
private theorem linkedByte_val_1e (p : Preset) :
    linkedByte p 30 = 0x83#8 ∧ linkedByte p 31 = 0x37#8 ∧
    linkedByte p 32 = 0x06#8 ∧ linkedByte p 33 = 0x10#8 := by cases p <;> decide
private theorem linkedByte_val_22 (p : Preset) :
    linkedByte p 34 = 0x03#8 ∧ linkedByte p 35 = 0x38#8 ∧
    linkedByte p 36 = 0x85#8 ∧ linkedByte p 37 = 0x10#8 := by cases p <;> decide
private theorem linkedByte_val_26 (p : Preset) :
    linkedByte p 38 = 0x2a#8 ∧ linkedByte p 39 = 0x98#8 := by cases p <;> decide
private theorem linkedByte_val_28_main :
    linkedByte .mainnet 40 = 0x93#8 ∧ linkedByte .mainnet 41 = 0x08#8 ∧
    linkedByte .mainnet 42 = 0x00#8 ∧ linkedByte .mainnet 43 = 0x24#8 := by decide
private theorem linkedByte_val_28_min :
    linkedByte .minimal 40 = 0x93#8 ∧ linkedByte .minimal 41 = 0x08#8 ∧
    linkedByte .minimal 42 = 0x80#8 ∧ linkedByte .minimal 43 = 0x14#8 := by decide
private theorem linkedByte_val_2c (p : Preset) :
    linkedByte p 44 = 0xb3#8 ∧ linkedByte p 45 = 0x08#8 ∧
    linkedByte p 46 = 0x17#8 ∧ linkedByte p 47 = 0x03#8 := by cases p <;> decide
private theorem linkedByte_val_30 (p : Preset) :
    linkedByte p 48 = 0x33#8 ∧ linkedByte p 49 = 0x06#8 ∧
    linkedByte p 50 = 0x18#8 ∧ linkedByte p 51 = 0x01#8 := by cases p <;> decide
private theorem linkedByte_val_34 (p : Preset) :
    linkedByte p 52 = 0xfd#8 ∧ linkedByte p 53 = 0x17#8 := by cases p <;> decide
private theorem linkedByte_val_36 (p : Preset) :
    linkedByte p 54 = 0xe5#8 ∧ linkedByte p 55 = 0xf3#8 := by cases p <;> decide
private theorem linkedByte_val_38 (p : Preset) :
    linkedByte p 56 = 0x83#8 ∧ linkedByte p 57 = 0x37#8 ∧
    linkedByte p 58 = 0x06#8 ∧ linkedByte p 59 = 0x11#8 := by cases p <;> decide
private theorem linkedByte_val_3c (p : Preset) :
    linkedByte p 60 = 0x91#8 ∧ linkedByte p 61 = 0xcf#8 := by cases p <;> decide
private theorem linkedByte_val_3e (p : Preset) :
    linkedByte p 62 = 0x83#8 ∧ linkedByte p 63 = 0x36#8 ∧
    linkedByte p 64 = 0x86#8 ∧ linkedByte p 65 = 0x11#8 := by cases p <;> decide
private theorem linkedByte_val_42 (p : Preset) :
    linkedByte p 66 = 0x13#8 ∧ linkedByte p 67 = 0xd7#8 ∧
    linkedByte p 68 = 0xa6#8 ∧ linkedByte p 69 = 0x00#8 := by cases p <;> decide
private theorem linkedByte_val_46 (p : Preset) :
    linkedByte p 70 = 0x11#8 ∧ linkedByte p 71 = 0xc3#8 := by cases p <;> decide
private theorem linkedByte_val_48 (p : Preset) :
    linkedByte p 72 = 0x7d#8 ∧ linkedByte p 73 = 0x17#8 := by cases p <;> decide
private theorem linkedByte_val_4a (p : Preset) :
    linkedByte p 74 = 0x36#8 ∧ linkedByte p 75 = 0x97#8 := by cases p <;> decide
private theorem linkedByte_val_4c (p : Preset) :
    linkedByte p 76 = 0x63#8 ∧ linkedByte p 77 = 0x69#8 ∧
    linkedByte p 78 = 0xd7#8 ∧ linkedByte p 79 = 0x00#8 := by cases p <;> decide
private theorem linkedByte_val_50 (p : Preset) :
    linkedByte p 80 = 0xba#8 ∧ linkedByte p 81 = 0x86#8 := by cases p <;> decide
private theorem linkedByte_val_52 (p : Preset) :
    linkedByte p 82 = 0xb6#8 ∧ linkedByte p 83 = 0x85#8 := by cases p <;> decide
private theorem linkedByte_val_54 (p : Preset) :
    linkedByte p 84 = 0x01#8 ∧ linkedByte p 85 = 0x45#8 := by cases p <;> decide
private theorem linkedByte_val_56 (p : Preset) :
    linkedByte p 86 = 0x82#8 ∧ linkedByte p 87 = 0x80#8 := by cases p <;> decide
private theorem linkedByte_val_58 (p : Preset) :
    linkedByte p 88 = 0x13#8 ∧ linkedByte p 89 = 0x05#8 ∧
    linkedByte p 90 = 0xb0#8 ∧ linkedByte p 91 = 0x02#8 := by cases p <;> decide
private theorem linkedByte_val_5c (p : Preset) :
    linkedByte p 92 = 0x82#8 ∧ linkedByte p 93 = 0x80#8 := by cases p <;> decide
private theorem linkedByte_val_5e (p : Preset) :
    linkedByte p 94 = 0x11#8 ∧ linkedByte p 95 = 0x45#8 := by cases p <;> decide
private theorem linkedByte_val_60 (p : Preset) :
    linkedByte p 96 = 0x82#8 ∧ linkedByte p 97 = 0x80#8 := by cases p <;> decide

private theorem lw_00 (p : Preset) : lWord p 0 = 0x10853803#32 := by
  have ⟨h0, h1, h2, h3⟩ := linkedByte_val_00 p; simp [lWord, h0, h1, h2, h3]
private theorem lh_04 (p : Preset) : lHalf p 4 = 0x982a#16 := by
  have ⟨h0, h1⟩ := linkedByte_val_04 p; simp [lHalf, h0, h1]
private theorem lw_06_main : lWord .mainnet 6 = 0x24000893#32 := by
  have ⟨h0, h1, h2, h3⟩ := linkedByte_val_06_main; simp [lWord, h0, h1, h2, h3]
private theorem lw_06_min : lWord .minimal 6 = 0x14800893#32 := by
  have ⟨h0, h1, h2, h3⟩ := linkedByte_val_06_min; simp [lWord, h0, h1, h2, h3]
private theorem lw_0a (p : Preset) : lWord p 0x0a = 0x031588b3#32 := by
  have ⟨h0, h1, h2, h3⟩ := linkedByte_val_0a p; simp [lWord, h0, h1, h2, h3]
private theorem lw_0e (p : Preset) : lWord p 0x0e = 0x01180633#32 := by
  have ⟨h0, h1, h2, h3⟩ := linkedByte_val_0e p; simp [lWord, h0, h1, h2, h3]
private theorem lw_12 (p : Preset) : lWord p 0x12 = 0x11863683#32 := by
  have ⟨h0, h1, h2, h3⟩ := linkedByte_val_12 p; simp [lWord, h0, h1, h2, h3]
private theorem lh_16 (p : Preset) : lHalf p 0x16 = 0x6a38#16 := by
  have ⟨h0, h1⟩ := linkedByte_val_16 p; simp [lHalf, h0, h1]
private theorem lh_18 (p : Preset) : lHalf p 0x18 = 0x57fd#16 := by
  have ⟨h0, h1⟩ := linkedByte_val_18 p; simp [lHalf, h0, h1]
private theorem lw_1a (p : Preset) : lWord p 0x1a = 0x02f70c63#32 := by
  have ⟨h0, h1, h2, h3⟩ := linkedByte_val_1a p; simp [lWord, h0, h1, h2, h3]
private theorem lw_1e (p : Preset) : lWord p 0x1e = 0x10063783#32 := by
  have ⟨h0, h1, h2, h3⟩ := linkedByte_val_1e p; simp [lWord, h0, h1, h2, h3]
private theorem lw_22 (p : Preset) : lWord p 0x22 = 0x10853803#32 := by
  have ⟨h0, h1, h2, h3⟩ := linkedByte_val_22 p; simp [lWord, h0, h1, h2, h3]
private theorem lh_26 (p : Preset) : lHalf p 0x26 = 0x982a#16 := by
  have ⟨h0, h1⟩ := linkedByte_val_26 p; simp [lHalf, h0, h1]
private theorem lw_28_main : lWord .mainnet 0x28 = 0x24000893#32 := by
  have ⟨h0, h1, h2, h3⟩ := linkedByte_val_28_main; simp [lWord, h0, h1, h2, h3]
private theorem lw_28_min : lWord .minimal 0x28 = 0x14800893#32 := by
  have ⟨h0, h1, h2, h3⟩ := linkedByte_val_28_min; simp [lWord, h0, h1, h2, h3]
private theorem lw_2c (p : Preset) : lWord p 0x2c = 0x031708b3#32 := by
  have ⟨h0, h1, h2, h3⟩ := linkedByte_val_2c p; simp [lWord, h0, h1, h2, h3]
private theorem lw_30 (p : Preset) : lWord p 0x30 = 0x01180633#32 := by
  have ⟨h0, h1, h2, h3⟩ := linkedByte_val_30 p; simp [lWord, h0, h1, h2, h3]
private theorem lh_34 (p : Preset) : lHalf p 0x34 = 0x17fd#16 := by
  have ⟨h0, h1⟩ := linkedByte_val_34 p; simp [lHalf, h0, h1]
private theorem lh_36 (p : Preset) : lHalf p 0x36 = 0xf3e5#16 := by
  have ⟨h0, h1⟩ := linkedByte_val_36 p; simp [lHalf, h0, h1]
private theorem lw_38 (p : Preset) : lWord p 0x38 = 0x11063783#32 := by
  have ⟨h0, h1, h2, h3⟩ := linkedByte_val_38 p; simp [lWord, h0, h1, h2, h3]
private theorem lh_3c (p : Preset) : lHalf p 0x3c = 0xcf91#16 := by
  have ⟨h0, h1⟩ := linkedByte_val_3c p; simp [lHalf, h0, h1]
private theorem lw_3e (p : Preset) : lWord p 0x3e = 0x11863683#32 := by
  have ⟨h0, h1, h2, h3⟩ := linkedByte_val_3e p; simp [lWord, h0, h1, h2, h3]
private theorem lw_42 (p : Preset) : lWord p 0x42 = 0x00a6d713#32 := by
  have ⟨h0, h1, h2, h3⟩ := linkedByte_val_42 p; simp [lWord, h0, h1, h2, h3]
private theorem lh_46 (p : Preset) : lHalf p 0x46 = 0xc311#16 := by
  have ⟨h0, h1⟩ := linkedByte_val_46 p; simp [lHalf, h0, h1]
private theorem lh_48 (p : Preset) : lHalf p 0x48 = 0x177d#16 := by
  have ⟨h0, h1⟩ := linkedByte_val_48 p; simp [lHalf, h0, h1]
private theorem lh_4a (p : Preset) : lHalf p 0x4a = 0x9736#16 := by
  have ⟨h0, h1⟩ := linkedByte_val_4a p; simp [lHalf, h0, h1]
private theorem lw_4c (p : Preset) : lWord p 0x4c = 0x00d76963#32 := by
  have ⟨h0, h1, h2, h3⟩ := linkedByte_val_4c p; simp [lWord, h0, h1, h2, h3]
private theorem lh_50 (p : Preset) : lHalf p 0x50 = 0x86ba#16 := by
  have ⟨h0, h1⟩ := linkedByte_val_50 p; simp [lHalf, h0, h1]
private theorem lh_52 (p : Preset) : lHalf p 0x52 = 0x85b6#16 := by
  have ⟨h0, h1⟩ := linkedByte_val_52 p; simp [lHalf, h0, h1]
private theorem lh_54 (p : Preset) : lHalf p 0x54 = 0x4501#16 := by
  have ⟨h0, h1⟩ := linkedByte_val_54 p; simp [lHalf, h0, h1]
private theorem lh_56 (p : Preset) : lHalf p 0x56 = 0x8082#16 := by
  have ⟨h0, h1⟩ := linkedByte_val_56 p; simp [lHalf, h0, h1]
private theorem lw_58 (p : Preset) : lWord p 0x58 = 0x02b00513#32 := by
  have ⟨h0, h1, h2, h3⟩ := linkedByte_val_58 p; simp [lWord, h0, h1, h2, h3]
private theorem lh_5c (p : Preset) : lHalf p 0x5c = 0x8082#16 := by
  have ⟨h0, h1⟩ := linkedByte_val_5c p; simp [lHalf, h0, h1]
private theorem lh_5e (p : Preset) : lHalf p 0x5e = 0x4511#16 := by
  have ⟨h0, h1⟩ := linkedByte_val_5e p; simp [lHalf, h0, h1]
private theorem lh_60 (p : Preset) : lHalf p 0x60 = 0x8082#16 := by
  have ⟨h0, h1⟩ := linkedByte_val_60 p; simp [lHalf, h0, h1]

private theorem not_rvc_00 (p : Preset) : isRVC (lHalf p 0) = false := by cases p <;> decide
private theorem not_rvc_06 (p : Preset) : isRVC (lHalf p 6) = false := by cases p <;> decide
private theorem not_rvc_0a (p : Preset) : isRVC (lHalf p 0x0a) = false := by cases p <;> decide
private theorem not_rvc_0e (p : Preset) : isRVC (lHalf p 0x0e) = false := by cases p <;> decide
private theorem not_rvc_12 (p : Preset) : isRVC (lHalf p 0x12) = false := by cases p <;> decide
private theorem not_rvc_1a (p : Preset) : isRVC (lHalf p 0x1a) = false := by cases p <;> decide
private theorem not_rvc_1e (p : Preset) : isRVC (lHalf p 0x1e) = false := by cases p <;> decide
private theorem not_rvc_22 (p : Preset) : isRVC (lHalf p 0x22) = false := by cases p <;> decide
private theorem not_rvc_28 (p : Preset) : isRVC (lHalf p 0x28) = false := by cases p <;> decide
private theorem not_rvc_2c (p : Preset) : isRVC (lHalf p 0x2c) = false := by cases p <;> decide
private theorem not_rvc_30 (p : Preset) : isRVC (lHalf p 0x30) = false := by cases p <;> decide
private theorem not_rvc_38 (p : Preset) : isRVC (lHalf p 0x38) = false := by cases p <;> decide
private theorem not_rvc_3e (p : Preset) : isRVC (lHalf p 0x3e) = false := by cases p <;> decide
private theorem not_rvc_42 (p : Preset) : isRVC (lHalf p 0x42) = false := by cases p <;> decide
private theorem not_rvc_4c (p : Preset) : isRVC (lHalf p 0x4c) = false := by cases p <;> decide
private theorem not_rvc_58 (p : Preset) : isRVC (lHalf p 0x58) = false := by cases p <;> decide

/-! ## Decoded Instructions -/

private abbrev i00 : instruction := .Make_instruction_L (.LOAD (0x108#12, .Regidx 10#5, .Regidx 16#5, false, 8))
private abbrev i04 : instruction := .Make_instruction_C (.C_ADD (.Regidx 16#5, .Regidx 10#5))
private def i06 (p : Preset) : instruction :=
  .Make_instruction_I (.ITYPE (BitVec.ofNat 12 (blockNodeSize p), .Regidx 0#5, .Regidx 17#5, .ADDI))
private abbrev i0a : instruction := .Make_instruction_M (.MUL (.Regidx 17#5, .Regidx 11#5, .Regidx 17#5,
  { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed }))
private abbrev i0e : instruction := .Make_instruction_R (.RTYPE (.Regidx 17#5, .Regidx 16#5, .Regidx 12#5, .ADD))
private abbrev i12 : instruction := .Make_instruction_L (.LOAD (0x118#12, .Regidx 12#5, .Regidx 13#5, false, 8))
private abbrev i16 : instruction := .Make_instruction_C (.C_LD (10#5, .Cregidx 4#3, .Cregidx 6#3))
private abbrev i18 : instruction := .Make_instruction_C (.C_LI (0x3f#6, .Regidx 15#5))
private abbrev i1a : instruction := .Make_instruction_B (.BTYPE (0x38#13, .Regidx 15#5, .Regidx 14#5, .BEQ))
private abbrev i1e : instruction := .Make_instruction_L (.LOAD (0x100#12, .Regidx 12#5, .Regidx 15#5, false, 8))
private abbrev i2c : instruction := .Make_instruction_M (.MUL (.Regidx 17#5, .Regidx 14#5, .Regidx 17#5,
  { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed }))
private abbrev i34 : instruction := .Make_instruction_C (.C_ADDI (0x3f#6, .Regidx 15#5))
private abbrev i36 : instruction := .Make_instruction_C (.C_BNEZ (0xf0#8, .Cregidx 7#3))
private abbrev i38 : instruction := .Make_instruction_L (.LOAD (0x110#12, .Regidx 12#5, .Regidx 15#5, false, 8))
private abbrev i3c : instruction := .Make_instruction_C (.C_BEQZ (14#8, .Cregidx 7#3))
private abbrev i42 : instruction := .Make_instruction_S (.SHIFTIOP (10#6, .Regidx 13#5, .Regidx 14#5, .SRLI))
private abbrev i46 : instruction := .Make_instruction_C (.C_BEQZ (2#8, .Cregidx 6#3))
private abbrev i48 : instruction := .Make_instruction_C (.C_ADDI (0x3f#6, .Regidx 14#5))
private abbrev i4a : instruction := .Make_instruction_C (.C_ADD (.Regidx 14#5, .Regidx 13#5))
private abbrev i4c : instruction := .Make_instruction_B (.BTYPE (0x12#13, .Regidx 13#5, .Regidx 14#5, .BLTU))
private abbrev i50 : instruction := .Make_instruction_C (.C_MV (.Regidx 13#5, .Regidx 14#5))
private abbrev i52 : instruction := .Make_instruction_C (.C_MV (.Regidx 11#5, .Regidx 13#5))
private abbrev i54 : instruction := .Make_instruction_C (.C_LI (0#6, .Regidx 10#5))
private abbrev i58 : instruction := .Make_instruction_I (.ITYPE (43#12, .Regidx 0#5, .Regidx 10#5, .ADDI))
private abbrev i5e : instruction := .Make_instruction_C (.C_LI (4#6, .Regidx 10#5))
private abbrev iRet : instruction := .Make_instruction_C (.C_JR (.Regidx 1#5))

private theorem run_extM_ok (m : SailMachine) (b : ScalarBoard m) :
    (currentlyEnabled .Ext_M).run m = .ok true m := by
  rw [currentlyEnabled.eq_def]
  simp [hartSupports, run_map, run_andM, run_readRegister m b.misa] <;> rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_00 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x10853803#32).run m = .ok i00 m := by
  unfold ext_decode encdec_backwards i00
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_04 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x982a#16).run m = .ok i04 m := by
  unfold ext_decode_compressed i04
  simp (config := {decide := true}) [encdec_compressed_backwards, bne_regidx,
    run_andM, run_encdec_reg_ok, zreg, zero_extend, Sail.BitVec.zeroExtend,
    Functions.xlen, run_zca_ok m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_06_main (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x24000893#32).run m = .ok (i06 .mainnet) m := by
  unfold ext_decode encdec_backwards i06
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_06_min (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x14800893#32).run m = .ok (i06 .minimal) m := by
  unfold ext_decode encdec_backwards i06
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_0a (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x031588b3#32).run m = .ok i0a m := by
  have hslice : BitVec.extractLsb' 12 (14 - 12 + 1) 0x031588b3#32 = 0b000#3 := by decide
  unfold ext_decode encdec_backwards i0a
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, run_orM, run_extM_ok m b, encdec_mul_op_backwards,
    Sail.BitVec.extractLsb, BitVec.extractLsb, hslice, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_0e (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x01180633#32).run m = .ok i0e m := by
  unfold ext_decode encdec_backwards i0e
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_12 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x11863683#32).run m = .ok i12 m := by
  unfold ext_decode encdec_backwards i12
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_16 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x6a38#16).run m = .ok i16 m := by
  unfold ext_decode_compressed encdec_compressed_backwards i16
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    run_zca_ok m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]

private theorem dec_18 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x57fd#16).run m = .ok i18 m := by
  unfold ext_decode_compressed encdec_compressed_backwards i18
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    run_zca_ok m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_1a (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x02f70c63#32).run m = .ok i1a m := by
  unfold ext_decode encdec_backwards i1a
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_1e (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x10063783#32).run m = .ok i1e m := by
  unfold ext_decode encdec_backwards i1e
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_2c (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x031708b3#32).run m = .ok i2c m := by
  have hslice : BitVec.extractLsb' 12 (14 - 12 + 1) 0x031708b3#32 = 0b000#3 := by decide
  unfold ext_decode encdec_backwards i2c
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, run_orM, run_extM_ok m b, encdec_mul_op_backwards,
    Sail.BitVec.extractLsb, BitVec.extractLsb, hslice, ite_false, ite_true]
  rfl

private theorem dec_34 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x17fd#16).run m = .ok i34 m := by
  unfold ext_decode_compressed encdec_compressed_backwards i34
  simp (config := {decide := true}) [bne_regidx, zreg, zero_extend, Sail.BitVec.zeroExtend,
    run_andM, run_encdec_reg_ok, Functions.xlen, run_zca_ok m b.bare,
    Sail.BitVec.extractLsb, BitVec.extractLsb]

private theorem dec_36 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xf3e5#16).run m = .ok i36 m := by
  unfold ext_decode_compressed encdec_compressed_backwards i36
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    run_zca_ok m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_38 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x11063783#32).run m = .ok i38 m := by
  unfold ext_decode encdec_backwards i38
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_3c (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xcf91#16).run m = .ok i3c m := by
  unfold ext_decode_compressed encdec_compressed_backwards i3c
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    run_zca_ok m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_42 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00a6d713#32).run m = .ok i42 m := by
  unfold ext_decode encdec_backwards i42
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_46 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xc311#16).run m = .ok i46 m := by
  unfold ext_decode_compressed encdec_compressed_backwards i46
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    run_zca_ok m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]

private theorem dec_48 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x177d#16).run m = .ok i48 m := by
  unfold ext_decode_compressed encdec_compressed_backwards i48
  simp (config := {decide := true}) [bne_regidx, zreg, zero_extend, Sail.BitVec.zeroExtend,
    run_andM, run_encdec_reg_ok, Functions.xlen, run_zca_ok m b.bare,
    Sail.BitVec.extractLsb, BitVec.extractLsb]

private theorem dec_4a (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x9736#16).run m = .ok i4a m := by
  unfold ext_decode_compressed i4a
  simp (config := {decide := true}) [encdec_compressed_backwards, bne_regidx,
    run_andM, run_encdec_reg_ok, zreg, zero_extend, Sail.BitVec.zeroExtend,
    Functions.xlen, run_zca_ok m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_4c (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00d76963#32).run m = .ok i4c m := by
  unfold ext_decode encdec_backwards i4c
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_50 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x86ba#16).run m = .ok i50 m := by
  unfold ext_decode_compressed encdec_compressed_backwards i50
  simp (config := {decide := true}) [bne_regidx, zreg, zero_extend, Sail.BitVec.zeroExtend,
    run_andM, run_encdec_reg_ok, Functions.xlen, run_zca_ok m b.bare,
    Sail.BitVec.extractLsb, BitVec.extractLsb]

private theorem dec_52 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x85b6#16).run m = .ok i52 m := by
  unfold ext_decode_compressed encdec_compressed_backwards i52
  simp (config := {decide := true}) [bne_regidx, zreg, zero_extend, Sail.BitVec.zeroExtend,
    run_andM, run_encdec_reg_ok, Functions.xlen, run_zca_ok m b.bare,
    Sail.BitVec.extractLsb, BitVec.extractLsb]

private theorem dec_54 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x4501#16).run m = .ok i54 m := by
  unfold ext_decode_compressed encdec_compressed_backwards i54
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    run_zca_ok m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_58 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x02b00513#32).run m = .ok i58 m := by
  unfold ext_decode encdec_backwards i58
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_5e (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x4511#16).run m = .ok i5e m := by
  unfold ext_decode_compressed encdec_compressed_backwards i5e
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    run_zca_ok m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]

private theorem dec_ret (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x8082#16).run m = .ok iRet m := by
  unfold ext_decode_compressed encdec_compressed_backwards iRet
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg, zero_extend,
    Sail.BitVec.zeroExtend, Functions.xlen, run_zca_ok m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]

/-! ## Symbolic Step Machine and Contract -/

private def instRet : instruction → Bool
  | .Make_instruction_C (.C_JR (.Regidx 1#5)) => true
  | _ => false

private def dataAccessesAt (s : CPU) : instruction → List DataAccess
  | .Make_instruction_L (.LOAD (0x108#12, .Regidx 10#5, .Regidx 16#5, false, 8)) =>
      [⟨false, s.reg 10#5 + 0x108#64, 8⟩]
  | .Make_instruction_L (.LOAD (0x118#12, .Regidx 12#5, .Regidx 13#5, false, 8)) =>
      [⟨false, s.reg 12#5 + 0x118#64, 8⟩]
  | .Make_instruction_C (.C_LD (10#5, .Cregidx 4#3, .Cregidx 6#3)) =>
      [⟨false, s.reg 12#5 + 0x50#64, 8⟩]
  | .Make_instruction_L (.LOAD (0x100#12, .Regidx 12#5, .Regidx 15#5, false, 8)) =>
      [⟨false, s.reg 12#5 + 0x100#64, 8⟩]
  | .Make_instruction_L (.LOAD (0x110#12, .Regidx 12#5, .Regidx 15#5, false, 8)) =>
      [⟨false, s.reg 12#5 + 0x110#64, 8⟩]
  | _ => []

private def cpuStep (s : CPU) (ins : instruction) : CPU :=
  match ins with
  | .Make_instruction_L (.LOAD (0x108#12, .Regidx 10#5, .Regidx 16#5, false, 8)) =>
      cpuPut (cpuAdvance s 4) 16#5 (read64Mem s.mem (s.reg 10#5 + 0x108#64))
  | .Make_instruction_C (.C_ADD (.Regidx 16#5, .Regidx 10#5)) =>
      cpuPut (cpuAdvance s 2) 16#5 (s.reg 16#5 + s.reg 10#5)
  | .Make_instruction_I (.ITYPE (imm, .Regidx 0#5, .Regidx 17#5, .ADDI)) =>
      cpuPut (cpuAdvance s 4) 17#5 (imm.signExtend 64)
  | .Make_instruction_M (.MUL (.Regidx 17#5, .Regidx 11#5, .Regidx 17#5, _)) =>
      cpuPut (cpuAdvance s 4) 17#5 (BitVec.ofNat 64 (((s.reg 11#5).toNat * (s.reg 17#5).toNat) % 2 ^ 64))
  | .Make_instruction_R (.RTYPE (.Regidx 17#5, .Regidx 16#5, .Regidx 12#5, .ADD)) =>
      cpuPut (cpuAdvance s 4) 12#5 (s.reg 16#5 + s.reg 17#5)
  | .Make_instruction_L (.LOAD (0x118#12, .Regidx 12#5, .Regidx 13#5, false, 8)) =>
      cpuPut (cpuAdvance s 4) 13#5 (read64Mem s.mem (s.reg 12#5 + 0x118#64))
  | .Make_instruction_C (.C_LD (10#5, .Cregidx 4#3, .Cregidx 6#3)) =>
      cpuPut (cpuAdvance s 2) 14#5 (read64Mem s.mem (s.reg 12#5 + 0x50#64))
  | .Make_instruction_C (.C_LI (0x3f#6, .Regidx 15#5)) =>
      cpuPut (cpuAdvance s 2) 15#5 0xffffffffffffffff#64
  | .Make_instruction_B (.BTYPE (0x38#13, .Regidx 15#5, .Regidx 14#5, .BEQ)) =>
      if s.reg 14#5 = s.reg 15#5 then { s with pc := s.pc + 0x38#64 } else cpuAdvance s 4
  | .Make_instruction_L (.LOAD (0x100#12, .Regidx 12#5, .Regidx 15#5, false, 8)) =>
      cpuPut (cpuAdvance s 4) 15#5 (read64Mem s.mem (s.reg 12#5 + 0x100#64))
  | .Make_instruction_M (.MUL (.Regidx 17#5, .Regidx 14#5, .Regidx 17#5, _)) =>
      cpuPut (cpuAdvance s 4) 17#5 (BitVec.ofNat 64 (((s.reg 14#5).toNat * (s.reg 17#5).toNat) % 2 ^ 64))
  | .Make_instruction_C (.C_ADDI (0x3f#6, .Regidx 15#5)) =>
      cpuPut (cpuAdvance s 2) 15#5 (s.reg 15#5 + 0xffffffffffffffff#64)
  | .Make_instruction_C (.C_BNEZ (0xf0#8, .Cregidx 7#3)) =>
      if s.reg 15#5 ≠ 0#64 then { s with pc := s.pc + 0xffffffffffffffe0#64 } else cpuAdvance s 2
  | .Make_instruction_L (.LOAD (0x110#12, .Regidx 12#5, .Regidx 15#5, false, 8)) =>
      cpuPut (cpuAdvance s 4) 15#5 (read64Mem s.mem (s.reg 12#5 + 0x110#64))
  | .Make_instruction_C (.C_BEQZ (14#8, .Cregidx 7#3)) =>
      if s.reg 15#5 = 0#64 then { s with pc := s.pc + 0x1c#64 } else cpuAdvance s 2
  | .Make_instruction_S (.SHIFTIOP (10#6, .Regidx 13#5, .Regidx 14#5, .SRLI)) =>
      cpuPut (cpuAdvance s 4) 14#5 (s.reg 13#5 >>> 10)
  | .Make_instruction_C (.C_BEQZ (2#8, .Cregidx 6#3)) =>
      if s.reg 14#5 = 0#64 then { s with pc := s.pc + 4#64 } else cpuAdvance s 2
  | .Make_instruction_C (.C_ADDI (0x3f#6, .Regidx 14#5)) =>
      cpuPut (cpuAdvance s 2) 14#5 (s.reg 14#5 + 0xffffffffffffffff#64)
  | .Make_instruction_C (.C_ADD (.Regidx 14#5, .Regidx 13#5)) =>
      cpuPut (cpuAdvance s 2) 14#5 (s.reg 14#5 + s.reg 13#5)
  | .Make_instruction_B (.BTYPE (0x12#13, .Regidx 13#5, .Regidx 14#5, .BLTU)) =>
      if (s.reg 14#5).toNat < (s.reg 13#5).toNat then { s with pc := s.pc + 0x12#64 } else cpuAdvance s 4
  | .Make_instruction_C (.C_MV (.Regidx 13#5, .Regidx 14#5)) =>
      cpuPut (cpuAdvance s 2) 13#5 (s.reg 14#5)
  | .Make_instruction_C (.C_MV (.Regidx 11#5, .Regidx 13#5)) =>
      cpuPut (cpuAdvance s 2) 11#5 (s.reg 13#5)
  | .Make_instruction_C (.C_LI (0#6, .Regidx 10#5)) =>
      cpuPut (cpuAdvance s 2) 10#5 0#64
  | .Make_instruction_I (.ITYPE (43#12, .Regidx 0#5, .Regidx 10#5, .ADDI)) =>
      cpuPut (cpuAdvance s 4) 10#5 43#64
  | .Make_instruction_C (.C_LI (4#6, .Regidx 10#5)) =>
      cpuPut (cpuAdvance s 2) 10#5 4#64
  | .Make_instruction_C (.C_JR (.Regidx 1#5)) => { s with pc := s.reg 1#5 }
  | _ => s

private theorem cpuStep_00 (s : CPU) :
    cpuStep s i00 = cpuPut (cpuAdvance s 4) 16#5 (read64Mem s.mem (s.reg 10#5 + 0x108#64)) := rfl
private theorem cpuStep_04 (s : CPU) :
    cpuStep s i04 = cpuPut (cpuAdvance s 2) 16#5 (s.reg 16#5 + s.reg 10#5) := rfl
private theorem cpuStep_06 (s : CPU) (p : Preset) :
    cpuStep s (i06 p) = cpuPut (cpuAdvance s 4) 17#5 ((BitVec.ofNat 12 (blockNodeSize p)).signExtend 64) := by
  cases p <;> rfl
private theorem cpuStep_0a (s : CPU) :
    cpuStep s i0a = cpuPut (cpuAdvance s 4) 17#5 (BitVec.ofNat 64 (((s.reg 11#5).toNat * (s.reg 17#5).toNat) % 2 ^ 64)) := rfl
private theorem cpuStep_0e (s : CPU) :
    cpuStep s i0e = cpuPut (cpuAdvance s 4) 12#5 (s.reg 16#5 + s.reg 17#5) := rfl
private theorem cpuStep_12 (s : CPU) :
    cpuStep s i12 = cpuPut (cpuAdvance s 4) 13#5 (read64Mem s.mem (s.reg 12#5 + 0x118#64)) := rfl
private theorem cpuStep_16 (s : CPU) :
    cpuStep s i16 = cpuPut (cpuAdvance s 2) 14#5 (read64Mem s.mem (s.reg 12#5 + 0x50#64)) := rfl
private theorem cpuStep_18 (s : CPU) :
    cpuStep s i18 = cpuPut (cpuAdvance s 2) 15#5 0xffffffffffffffff#64 := rfl
private theorem cpuStep_1a (s : CPU) :
    cpuStep s i1a = if s.reg 14#5 = s.reg 15#5 then { s with pc := s.pc + 0x38#64 } else cpuAdvance s 4 := rfl
private theorem cpuStep_1e (s : CPU) :
    cpuStep s i1e = cpuPut (cpuAdvance s 4) 15#5 (read64Mem s.mem (s.reg 12#5 + 0x100#64)) := rfl
private theorem cpuStep_2c (s : CPU) :
    cpuStep s i2c = cpuPut (cpuAdvance s 4) 17#5 (BitVec.ofNat 64 (((s.reg 14#5).toNat * (s.reg 17#5).toNat) % 2 ^ 64)) := rfl
private theorem cpuStep_34 (s : CPU) :
    cpuStep s i34 = cpuPut (cpuAdvance s 2) 15#5 (s.reg 15#5 + 0xffffffffffffffff#64) := rfl
private theorem cpuStep_36 (s : CPU) :
    cpuStep s i36 = if s.reg 15#5 ≠ 0#64 then { s with pc := s.pc + 0xffffffffffffffe0#64 } else cpuAdvance s 2 := rfl
private theorem cpuStep_38 (s : CPU) :
    cpuStep s i38 = cpuPut (cpuAdvance s 4) 15#5 (read64Mem s.mem (s.reg 12#5 + 0x110#64)) := rfl
private theorem cpuStep_3c (s : CPU) :
    cpuStep s i3c = if s.reg 15#5 = 0#64 then { s with pc := s.pc + 0x1c#64 } else cpuAdvance s 2 := rfl
private theorem cpuStep_42 (s : CPU) :
    cpuStep s i42 = cpuPut (cpuAdvance s 4) 14#5 (s.reg 13#5 >>> 10) := rfl
private theorem cpuStep_46 (s : CPU) :
    cpuStep s i46 = if s.reg 14#5 = 0#64 then { s with pc := s.pc + 4#64 } else cpuAdvance s 2 := rfl
private theorem cpuStep_48 (s : CPU) :
    cpuStep s i48 = cpuPut (cpuAdvance s 2) 14#5 (s.reg 14#5 + 0xffffffffffffffff#64) := rfl
private theorem cpuStep_4a (s : CPU) :
    cpuStep s i4a = cpuPut (cpuAdvance s 2) 14#5 (s.reg 14#5 + s.reg 13#5) := rfl
private theorem cpuStep_4c (s : CPU) :
    cpuStep s i4c = if (s.reg 14#5).toNat < (s.reg 13#5).toNat then { s with pc := s.pc + 0x12#64 } else cpuAdvance s 4 := rfl
private theorem cpuStep_50 (s : CPU) :
    cpuStep s i50 = cpuPut (cpuAdvance s 2) 13#5 (s.reg 14#5) := rfl
private theorem cpuStep_52 (s : CPU) :
    cpuStep s i52 = cpuPut (cpuAdvance s 2) 11#5 (s.reg 13#5) := rfl
private theorem cpuStep_54 (s : CPU) :
    cpuStep s i54 = cpuPut (cpuAdvance s 2) 10#5 0#64 := rfl
private theorem cpuStep_58 (s : CPU) :
    cpuStep s i58 = cpuPut (cpuAdvance s 4) 10#5 43#64 := rfl
private theorem cpuStep_5e (s : CPU) :
    cpuStep s i5e = cpuPut (cpuAdvance s 2) 10#5 4#64 := rfl
private theorem cpuStep_ret (s : CPU) :
    cpuStep s iRet = { s with pc := s.reg 1#5 } := rfl

private theorem cpu_pc_branch_reg (s : CPU) (c : Prop) [Decidable c] (pc' : Addr) (n : Nat) (r : Reg) :
    (if c then { s with pc := pc' } else cpuAdvance s n).reg r = s.reg r := by
  split <;> rfl

private theorem cpu_pc_branch_mem (s : CPU) (c : Prop) [Decidable c] (pc' : Addr) (n : Nat) :
    (if c then { s with pc := pc' } else cpuAdvance s n).mem = s.mem := by
  split <;> rfl

private theorem cpu_with_pc_reg (s : CPU) (pc' : Addr) (r : Reg) :
    ({ s with pc := pc' } : CPU).reg r = s.reg r := rfl

abbrev SailWalk := GenericSailWalk instRet dataAccessesAt cpuStep

private theorem SailWalk.unique {canRead : Addr → Nat → Bool}
    {m m₁' m₂' : SailMachine} {s s₁' s₂' : CPU} {evs₁ evs₂ : List Event}
    (w₁ : SailWalk canRead m s m₁' s₁' evs₁)
    (w₂ : SailWalk canRead m s m₂' s₂' evs₂) :
    m₁' = m₂' ∧ s₁' = s₂' ∧ evs₁ = evs₂ :=
  GenericSailWalk.unique w₁ w₂

private inductive SailSeg (canRead : Addr → Nat → Bool) :
    SailMachine → CPU → SailMachine → CPU → List Event → Prop
  | nil {m : SailMachine} (s : CPU) : SailSeg canRead m s m s []
  | step {m m1 mf : SailMachine} {s s1 sf : CPU} {ins : instruction} {evs : List Event}
      (hnret : instRet ins = false)
      (hstep : stepScalar.run m = .ok (some ins) m1)
      (hcpu : s1 = cpuStep s ins)
      (hag : StateAgrees canRead m1 s1)
      (rest : SailSeg canRead m1 s1 mf sf evs) :
      SailSeg canRead m s mf sf
        ({ pc := s.pc, sp := s.reg 2#5, accesses := dataAccessesAt s ins, target := none } :: evs)

private theorem SailSeg.toWalk {canRead : Addr → Nat → Bool}
    {m m1 mf : SailMachine} {s s1 sf : CPU} {evs1 evs2 : List Event}
    (h1 : SailSeg canRead m s m1 s1 evs1)
    (h2 : SailWalk canRead m1 s1 mf sf evs2) :
    SailWalk canRead m s mf sf (evs1 ++ evs2) := by
  induction h1 with
  | nil _ => exact h2
  | step hnret hstep hcpu hag _ ih =>
    exact .step hnret hstep hcpu hag (ih h2)

def HasImage (e : Env) (p : Preset) : Prop :=
  e.textBytes = 98 ∧
  e.entryOffset = 0 ∧
  e.board = ScalarBoard e.sail ∧
  e.view = StateAgrees e.canRead e.sail e.cpu ∧
  e.placed = (RAMWindow e.base 100 ∧ e.base.toNat % 4 = 0 ∧
    (∀ i < 98, e.cpu.mem (e.base + BitVec.ofNat 64 i) = linkedByte p i) ∧
    e.canRead (e.base + 98#64) 1 = true ∧ e.canRead (e.base + 99#64) 1 = true) ∧
  e.imageRead = (∀ q, Within e.base.toNat 98 q → e.canRead q 1 = true) ∧
  (∀ q, e.canRead q 1 = true → RAMWindow q 1) ∧
  e.execRun = SailWalk e.canRead

def fixEnv (e : Env) : Prop :=
  ∃ v ∈ variants, HasImage e v.preset

def VariantMatch (e : Env) (p : Preset) : Prop :=
  ∃ v ∈ variants, v.preset = p ∧ HasImage e v.preset

def machine : Lantern.Contract.Machine Args :=
  let base := Lantern.Proofs.RISCV64.Contract.machine spec argsList fixEnv
  { base with admissible := fun e m a => base.admissible e m a ∧ VariantMatch e a.preset }

/-! ## Fetch & Arithmetic Helpers -/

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
  have hrhs : (((x.toNat * y.toNat) % 2 ^ 64 : Nat) : Int) =
      ((x.toNat * y.toNat : Nat) : Int) % (2 ^ 64 : Int) := by
    rw [Int.natCast_emod]; rfl
  exact Int.ofNat.inj (hlhs.trans (hz.trans hrhs.symm))

private theorem exec_MUL_run (m : SailMachine) (s : CPU) (hagree : RegistersAgree m s)
    (rs2 rs1 rd : Reg) (op : mul_op) :
    (executeSupported (.Make_instruction_M (.MUL (.Regidx rs2, .Regidx rs1, .Regidx rd, op)))).run m =
      .ok (.Retire_Success ())
        (writeGpr m rd (mult_to_bits_half (l := 64) op.signed_rs1 op.signed_rs2
          (s.reg rs1) (s.reg rs2) op.result_part)) := by
  change (execute_MUL (.Regidx rs2) (.Regidx rs1) (.Regidx rd) op).run m = _
  unfold execute_MUL
  simp [run_map, run_readGpr m s hagree, run_writeGpr, Functions.xlen, RETIRE_SUCCESS]

private theorem img_read2 {p : Preset} {base : Addr} {mem : Lantern.Reference.Memory}
    (himg : ∀ i < 98, mem (base + BitVec.ofNat 64 i) = linkedByte p i)
    (off : Nat) (hoff : off + 2 ≤ 98) :
    readValue mem (base + BitVec.ofNat 64 off) 2 = lHalf p off := by
  simp only [readValue, readValue.eq_1, lHalf]
  have h1 : base + BitVec.ofNat 64 off + 1#64 = base + BitVec.ofNat 64 (off + 1) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [h1, himg (off + 1) (by omega), himg off (by omega)]

private theorem img_read4 {p : Preset} {base : Addr} {mem : Lantern.Reference.Memory}
    (himg : ∀ i < 98, mem (base + BitVec.ofNat 64 i) = linkedByte p i)
    (off : Nat) (hoff : off + 4 ≤ 98) :
    readValue mem (base + BitVec.ofNat 64 off) 4 = lWord p off := by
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

private theorem fetch_map_100 {canRead : Addr → Nat → Bool}
    (base : Addr) (himgRead : ∀ q, Within base.toNat 98 q → canRead q 1 = true)
    (hpad : canRead (base + 98#64) 1 = true ∧ canRead (base + 99#64) 1 = true)
    (hwin : RAMWindow base 100) (off k : Nat) (hk : off + k ≤ 100) :
    canReadSpan canRead (base + BitVec.ofNat 64 off) k = true := by
  apply canReadSpan_of
  intro j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  by_cases hlt : off + j < 98
  · apply himgRead
    unfold Within
    have hno := hwin.noWrap
    have hnat : (base + BitVec.ofNat 64 (off + j)).toNat = base.toNat + (off + j) := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : off + j < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : base.toNat + (off + j) < 2 ^ 64)]
    rw [hnat]; omega
  · rcases (by omega : off + j = 98 ∨ off + j = 99) with h | h
    · rw [h]; exact hpad.1
    · rw [h]; exact hpad.2

private theorem pc_mod2 (base : Addr) (hba : base.toNat % 4 = 0) (hwin : RAMWindow base 100)
    (off : Nat) (hoff : off < 100) (heven : off % 2 = 0) :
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
private theorem lp64dPreserved_ne_10 {r : Nat} (hr : r ∈ lp64dPreservedRegs) : BitVec.ofNat 5 r ≠ 10#5 := by
  simp [lp64dPreservedRegs] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
private theorem lp64dPreserved_ne_11 {r : Nat} (hr : r ∈ lp64dPreservedRegs) : BitVec.ofNat 5 r ≠ 11#5 := by
  simp [lp64dPreservedRegs] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
private theorem lp64dPreserved_ne_12 {r : Nat} (hr : r ∈ lp64dPreservedRegs) : BitVec.ofNat 5 r ≠ 12#5 := by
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
private theorem lp64dPreserved_ne_17 {r : Nat} (hr : r ∈ lp64dPreservedRegs) : BitVec.ofNat 5 r ≠ 17#5 := by
  simp [lp64dPreservedRegs] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

/-! ## Store / Node Arithmetic Helpers -/

private theorem fits_bo {x : Nat} (h : Fits x STORE_FIXED) : Fits (x + STORE_BLOCKS_OFFSET) 8 := by
  unfold Fits at h ⊢; unfold STORE_FIXED CONFIG_SIZE at h; unfold STORE_BLOCKS_OFFSET; omega

private theorem addr_add_always (a k : Nat) : addr a + BitVec.ofNat 64 k = addr (a + k) := by
  unfold addr; rw [← BitVec.ofNat_add]

private theorem bitvec_succ_add_neg1 (k : Nat) :
    BitVec.ofNat 64 (k + 1) + 0xffffffffffffffff#64 = BitVec.ofNat 64 k := by
  rw [show (0xffffffffffffffff#64 : BitVec 64) = -1#64 from rfl, BitVec.ofNat_add, BitVec.add_assoc]
  simp

private theorem blockNodeAddr_mod8 {p : Preset} {m : Lantern.Reference.Memory} {a : Args}
    (hs : a.store % 8 = 0) (hb : blocksPartOffset m a % 8 = 0) (idx : Nat) :
    blockNodeAddr p m a idx % 8 = 0 := by
  unfold blockNodeAddr blocksBase
  cases p <;> dsimp [blockNodeSize] <;> omega

private theorem fits_node_field {p : Preset} {m : Lantern.Reference.Memory} {a : Args} {idx off : Nat}
    (hfit : Fits (blocksBase m a) (blocksCount m a * blockNodeSize p))
    (hidx : idx < blocksCount m a) (hoff : off + 8 ≤ blockNodeSize p) :
    Fits (blockNodeAddr p m a idx + off) 8 := by
  have hmul : (idx + 1) * blockNodeSize p ≤ blocksCount m a * blockNodeSize p :=
    Nat.mul_le_mul_right _ (by omega)
  rw [Nat.succ_mul] at hmul
  unfold Fits at hfit ⊢; unfold blockNodeAddr; omega

private theorem blocksPartOffset_lt (m : Lantern.Reference.Memory) (a : Args) :
    blocksPartOffset m a < 2 ^ 64 := by
  unfold blocksPartOffset; exact Lantern.Reference.GetMaxPayloadGasLimit.u64At_lt m _

private theorem nodeParent_lt (p : Preset) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) :
    nodeParent p m a i < 2 ^ 64 := by
  unfold nodeParent; exact Lantern.Reference.GetMaxPayloadGasLimit.u64At_lt m _

private theorem nodeParentPayload_lt (p : Preset) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) :
    nodeParentPayload p m a i < 2 ^ 64 := by
  unfold nodeParentPayload; exact Lantern.Reference.GetMaxPayloadGasLimit.u64At_lt m _

private theorem nodePayloadVerified_lt (p : Preset) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) :
    nodePayloadVerified p m a i < 2 ^ 64 := by
  unfold nodePayloadVerified; exact Lantern.Reference.GetMaxPayloadGasLimit.u64At_lt m _

private theorem nodeGasLimit_lt (p : Preset) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) :
    nodeGasLimit p m a i < 2 ^ 64 := by
  unfold nodeGasLimit; exact Lantern.Reference.GetMaxPayloadGasLimit.u64At_lt m _

private theorem readLE_congr (m₁ m₂ : Lantern.Reference.Memory) (b : Nat) :
    ∀ w, (∀ j < w, m₁ (addr (b + j)) = m₂ (addr (b + j))) →
      readLE m₁ b w = readLE m₂ b w
  | 0, _ => rfl
  | w + 1, h => by
    have h0 := h 0 (by omega)
    have hrest : readLE m₁ (b + 1) w = readLE m₂ (b + 1) w :=
      readLE_congr m₁ m₂ (b + 1) w fun j hj => by
        have := h (j + 1) (by omega)
        rwa [Nat.add_comm j 1, ← Nat.add_assoc] at this
    simp only [readLE, byteAt, Nat.add_zero] at *
    rw [h0, hrest]

private theorem u64At_congr {m₁ m₂ : Lantern.Reference.Memory} {b₁ b₂ : Nat}
    (hb : b₁ = b₂) (h : ∀ j < 8, m₁ (addr (b₁ + j)) = m₂ (addr (b₂ + j))) :
    u64At m₁ b₁ = u64At m₂ b₂ := by
  subst hb
  exact readLE_congr m₁ m₂ b₁ 8 h

private theorem within_of_add {base off len j : Nat}
    (hfit : Fits base len) (hoff : off + 8 ≤ len) (hj : j < 8) :
    Within base len (Lantern.Reference.addr (base + off) + BitVec.ofNat 64 j) := by
  have hsum : base + off + j < 2 ^ 64 := by unfold Fits at hfit; omega
  rw [addr_add_nat (base + off) j hsum]
  unfold Within Lantern.Reference.addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsum]; omega

private theorem canRead_within {canRead : Addr → Nat → Bool} {m : Lantern.Reference.Memory} {a : Args}
    (hread : ∀ p, spec.readable m a p → canRead p 1 = true)
    {b : Nat} (hrd : ∀ j < 8, spec.readable m a (Lantern.Reference.addr (b + j))) :
    ∀ j < 8, canRead (Lantern.Reference.addr b + BitVec.ofNat 64 j) 1 = true := by
  intro j hj
  rw [addr_add_always b j]
  exact hread _ (hrd j hj)

private theorem canRead_store_field {canRead : Addr → Nat → Bool} {m : Lantern.Reference.Memory} {a : Args}
    (hread : ∀ p, spec.readable m a p → canRead p 1 = true)
    (hstore : Fits a.store STORE_FIXED) {off : Nat} (hoff : off + 8 ≤ STORE_FIXED) :
    ∀ j < 8, canRead (Lantern.Reference.addr (a.store + off) + BitVec.ofNat 64 j) 1 = true := by
  apply canRead_within hread
  intro j hj
  refine Or.inl ?_
  change Within a.store STORE_FIXED (Lantern.Reference.addr (a.store + off + j))
  dsimp only [Within, Lantern.Reference.addr]
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hstore; omega)]
  omega

private theorem canRead_node_field {canRead : Addr → Nat → Bool} {m : Lantern.Reference.Memory} {a : Args}
    (hread : ∀ p, spec.readable m a p → canRead p 1 = true)
    (hfit_base : Fits (blocksBase m a) (blocksCount m a * blockNodeSize a.preset))
    {idx off : Nat} (hidx : idx < blocksCount m a) (hoff : off + 8 ≤ blockNodeSize a.preset) :
    ∀ j < 8, canRead (Lantern.Reference.addr (blockNodeAddr a.preset m a idx + off) + BitVec.ofNat 64 j) 1 = true := by
  apply canRead_within hread
  intro j hj
  refine Or.inr ?_
  change Within (blocksBase m a) (blocksCount m a * blockNodeSize a.preset)
    (Lantern.Reference.addr (blockNodeAddr a.preset m a idx + off + j))
  have hstride_le : (idx + 1) * blockNodeSize a.preset ≤ blocksCount m a * blockNodeSize a.preset :=
    Nat.mul_le_mul_right _ (by omega)
  have hlt_blk : idx * blockNodeSize a.preset + (off + j) <
      blocksCount m a * blockNodeSize a.preset := by
    calc idx * blockNodeSize a.preset + (off + j)
        < idx * blockNodeSize a.preset + blockNodeSize a.preset := by omega
      _ = (idx + 1) * blockNodeSize a.preset := (Nat.succ_mul idx _).symm
      _ ≤ blocksCount m a * blockNodeSize a.preset := hstride_le
  have hfit_sum : blockNodeAddr a.preset m a idx + off + j < 2 ^ 64 := by
    unfold Fits at hfit_base; unfold blockNodeAddr; omega
  dsimp only [Within, Lantern.Reference.addr]
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfit_sum]
  unfold blockNodeAddr; omega

/-! ## Generic and Per-Instruction Step Lemmas -/

private theorem step_load8_imm {canRead : Addr → Nat → Bool} (p : Preset)
    (m : SailMachine) (s : CPU) (base : Addr) (off : Nat) (hoff : off + 4 ≤ 98)
    (heven : off % 2 = 0) (hw32 : BitVec 32) (hlw : lWord p off = hw32)
    (hnrvc_w : isRVC (lHalf p off) = false)
    (imm12 : BitVec 12) (rs1 rd : Reg) (inst : instruction)
    (hinst : inst = .Make_instruction_L (.LOAD (imm12, .Regidx rs1, .Regidx rd, false, 8)))
    (hdec : (ext_decode hw32).run m = .ok inst m)
    (hse_eq : imm12.signExtend 64 = BitVec.ofNat 64 imm12.toNat)
    (fld : Nat) (hfld_fit : Fits fld 8) (hfld_al : fld % 8 = 0)
    (haddr_eq : s.reg rs1 + BitVec.ofNat 64 imm12.toNat = addr fld)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base 100) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < 98, s.mem (base + BitVec.ofNat 64 i) = linkedByte p i)
    (himgRead : ∀ q, Within base.toNat 98 q → canRead q 1 = true)
    (hpad : canRead (base + 98#64) 1 = true ∧ canRead (base + 99#64) 1 = true)
    (hrw : ∀ q, canRead q 1 = true → RAMWindow q 1)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hperm : ∀ j < 8, canRead (addr fld + BitVec.ofNat 64 j) 1 = true) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuPut (cpuAdvance s 4) rd (read64Mem s.mem (s.reg rs1 + BitVec.ofNat 64 imm12.toNat))) := by
  have hpc2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 base hba hwin off (by omega) heven
  have hread4 : readValue s.mem s.pc 4 = hw32 := by rw [hpc, img_read4 himg off hoff, hlw]
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, img_read2 himg off (by omega), hnrvc_w]
  have hfld_lt : fld < 2 ^ 64 := by unfold Fits at hfld_fit; omega
  have hfld_add8 : fld + 8 ≤ 2 ^ 64 := by unfold Fits at hfld_fit; omega
  have had_lt : (addr fld).toNat + 8 ≤ 2 ^ 64 := by
    rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfld_lt]; exact hfld_add8
  have hadd : s.reg rs1 + imm12.signExtend 64 = addr fld := by rw [hse_eq, haddr_eq]
  have hwin_fld : RAMWindow (s.reg rs1 + imm12.signExtend 64) 8 := by
    rw [hadd]; exact ramWindow8_of had_lt hrw hperm
  have hal_fld : (s.reg rs1 + imm12.signExtend 64).toNat % 8 = 0 := by
    rw [hadd, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfld_lt]; exact hfld_al
  have hspan_fld : canReadSpan canRead (s.reg rs1 + imm12.signExtend 64) 8 = true := by
    rw [hadd]; exact canReadSpan_of 8 hperm
  have hret := retire_gpr m s hagree hboard 4 inst rd
    (read64Mem s.mem (s.reg rs1 + BitVec.ofNat 64 imm12.toNat)) (by
      have hbd := hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 4).pc)
      have hrg := hagree.regs.next (cpuAdvance s 4).pc
      have hrm := hagree.ram.of_mem_eq (after := setNextPC m (cpuAdvance s 4).pc) rfl
      have he := execute_LOAD8_RAM (setNextPC m (cpuAdvance s 4).pc) s rs1 rd imm12
        hbd hrg hrm hwin_fld hal_fld hspan_fld
      simpa [hinst, hse_eq] using he)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  refine ⟨m', stepScalar_base m m' s hagree hboard hpc2
    (by rw [hpc]; exact hwin.offset (k := off) (size := 4) (by omega))
    (fun _ => by rw [hpc]; exact fetch_map_100 base himgRead hpad hwin off 4 (by omega))
    (fun _ => by rw [hpc]; exact fetch_map_100 base himgRead hpad hwin off 2 (by omega))
    (fun _ => by rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]; exact fetch_map_100 base himgRead hpad hwin (off + 2) 2 (by omega))
    hw32 hread4 hnrvc inst hdec hm', hb', hag'⟩

private theorem step_cld_imm {canRead : Addr → Nat → Bool} (p : Preset)
    (m : SailMachine) (s : CPU) (base : Addr) (off : Nat) (hoff2 : off + 2 ≤ 98) (hoff4 : off + 4 ≤ 100)
    (heven : off % 2 = 0) (hw16 : BitVec 16) (hlh : lHalf p off = hw16) (hrvc_w : isRVC hw16 = true)
    (uimm : BitVec 5) (imm12 : BitVec 12) (himm_eq : zero_extend (m := 12) (uimm +++ 0b000#3) = imm12)
    (hse_eq : imm12.signExtend 64 = BitVec.ofNat 64 imm12.toNat)
    (rs1' rd' : BitVec 3) (rs1 rd : Reg)
    (hc1 : creg2reg_idx (.Cregidx rs1') = .Regidx rs1)
    (hc2 : creg2reg_idx (.Cregidx rd') = .Regidx rd)
    (inst : instruction) (hinst : inst = .Make_instruction_C (.C_LD (uimm, .Cregidx rs1', .Cregidx rd')))
    (hdec : (ext_decode_compressed hw16).run m = .ok inst m)
    (fld : Nat) (hfld_fit : Fits fld 8) (hfld_al : fld % 8 = 0)
    (haddr_eq : s.reg rs1 + BitVec.ofNat 64 imm12.toNat = addr fld)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base 100) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < 98, s.mem (base + BitVec.ofNat 64 i) = linkedByte p i)
    (himgRead : ∀ q, Within base.toNat 98 q → canRead q 1 = true)
    (hpad : canRead (base + 98#64) 1 = true ∧ canRead (base + 99#64) 1 = true)
    (hrw : ∀ q, canRead q 1 = true → RAMWindow q 1)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hperm : ∀ j < 8, canRead (addr fld + BitVec.ofNat 64 j) 1 = true) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuPut (cpuAdvance s 2) rd (read64Mem s.mem (s.reg rs1 + BitVec.ofNat 64 imm12.toNat))) := by
  have hpc2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 base hba hwin off (by omega) heven
  have hread2 : readValue s.mem s.pc 2 = hw16 := by rw [hpc, img_read2 himg off hoff2, hlh]
  have hfld_lt : fld < 2 ^ 64 := by unfold Fits at hfld_fit; omega
  have hfld_add8 : fld + 8 ≤ 2 ^ 64 := by unfold Fits at hfld_fit; omega
  have had_lt : (addr fld).toNat + 8 ≤ 2 ^ 64 := by
    rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfld_lt]; exact hfld_add8
  have hadd : s.reg rs1 + imm12.signExtend 64 = addr fld := by rw [hse_eq, haddr_eq]
  have hwin_fld : RAMWindow (s.reg rs1 + imm12.signExtend 64) 8 := by
    rw [hadd]; exact ramWindow8_of had_lt hrw hperm
  have hal_fld : (s.reg rs1 + imm12.signExtend 64).toNat % 8 = 0 := by
    rw [hadd, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfld_lt]; exact hfld_al
  have hspan_fld : canReadSpan canRead (s.reg rs1 + imm12.signExtend 64) 8 = true := by
    rw [hadd]; exact canReadSpan_of 8 hperm
  let exp : instruction := .Make_instruction_L (.LOAD (imm12, .Regidx rs1, .Regidx rd, false, 8))
  have hexpand : (executeSupported inst).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp) (setNextPC m (cpuAdvance s 2).pc) := by
    subst hinst
    dsimp only [executeSupported, executeScalar, exp]
    simp [hc1, hc2, zero_extend, Sail.BitVec.zeroExtend]
    simpa [zero_extend, Sail.BitVec.zeroExtend] using himm_eq
  have hexec : (executeSupported exp).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.Retire_Success ())
        (writeGpr (setNextPC m (cpuAdvance s 2).pc) rd (read64Mem s.mem (addr fld))) := by
    have hbd := hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 2).pc)
    have hrg := hagree.regs.next (cpuAdvance s 2).pc
    have hrm := hagree.ram.of_mem_eq (after := setNextPC m (cpuAdvance s 2).pc) rfl
    have he := execute_LOAD8_RAM (setNextPC m (cpuAdvance s 2).pc) s rs1 rd imm12
      hbd hrg hrm hwin_fld hal_fld hspan_fld
    simpa [exp, hadd] using he
  obtain ⟨m', hm', hb', hag'⟩ :=
    retire_gpr_expanded m s hagree hboard 2 inst exp rd
      (read64Mem s.mem (addr fld)) hexpand hexec
  have hag'' : StateAgrees canRead m' (cpuPut (cpuAdvance s 2) rd (read64Mem s.mem (s.reg rs1 + BitVec.ofNat 64 imm12.toNat))) := by
    change StateAgrees canRead m' (cpuPut (cpuAdvance s 2) rd (read64Mem s.mem (s.reg rs1 + BitVec.ofNat 64 imm12.toNat)))
    rw [haddr_eq]; exact hag'
  refine ⟨m', stepScalar_rvc m m' s hagree hboard hpc2
    (by rw [hpc]; exact hwin.offset (k := off) (size := 2) (by omega))
    (fun _ => by rw [hpc]; exact hwin.offset (k := off) (size := 4) hoff4)
    (fun _ => by rw [hpc]; exact fetch_map_100 base himgRead hpad hwin off 2 (by omega))
    (fun _ => by rw [hpc]; exact fetch_map_100 base himgRead hpad hwin off 4 hoff4)
    hw16 hread2 hrvc_w inst hdec hm', hb', hag''⟩

private theorem step_cadd_reg {canRead : Addr → Nat → Bool} (p : Preset)
    (m : SailMachine) (s : CPU) (base : Addr) (off : Nat) (hoff2 : off + 2 ≤ 98) (hoff4 : off + 4 ≤ 100)
    (heven : off % 2 = 0) (hw16 : BitVec 16) (hlh : lHalf p off = hw16) (hrvc_w : isRVC hw16 = true)
    (rd rs2 : Reg) (inst : instruction)
    (hinst : inst = .Make_instruction_C (.C_ADD (.Regidx rd, .Regidx rs2)))
    (hdec : (ext_decode_compressed hw16).run m = .ok inst m)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base 100) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < 98, s.mem (base + BitVec.ofNat 64 i) = linkedByte p i)
    (himgRead : ∀ q, Within base.toNat 98 q → canRead q 1 = true)
    (hpad : canRead (base + 98#64) 1 = true ∧ canRead (base + 99#64) 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuPut (cpuAdvance s 2) rd (s.reg rd + s.reg rs2)) := by
  have hpc2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 base hba hwin off (by omega) heven
  have hread2 : readValue s.mem s.pc 2 = hw16 := by rw [hpc, img_read2 himg off hoff2, hlh]
  let exp : instruction := .Make_instruction_R (.RTYPE (.Regidx rs2, .Regidx rd, .Regidx rd, .ADD))
  let next := setNextPC m (cpuAdvance s 2).pc
  have hexpand : (executeSupported inst).run next = .ok (.ExecuteAs exp) next := by
    subst hinst; rfl
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next rd (s.reg rd + s.reg rs2)) :=
    exec_RTYPE next s (hagree.regs.next (cpuAdvance s 2).pc) rs2 rd rd .ADD
  obtain ⟨m', hm', hb', hag'⟩ :=
    retire_gpr_expanded m s hagree hboard 2 inst exp rd (s.reg rd + s.reg rs2) hexpand hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hpc2
    (by rw [hpc]; exact hwin.offset (k := off) (size := 2) (by omega))
    (fun _ => by rw [hpc]; exact hwin.offset (k := off) (size := 4) hoff4)
    (fun _ => by rw [hpc]; exact fetch_map_100 base himgRead hpad hwin off 2 (by omega))
    (fun _ => by rw [hpc]; exact fetch_map_100 base himgRead hpad hwin off 4 hoff4)
    hw16 hread2 hrvc_w inst hdec hm', hb', hag'⟩

private theorem step_cmv_reg {canRead : Addr → Nat → Bool} (p : Preset)
    (m : SailMachine) (s : CPU) (base : Addr) (off : Nat) (hoff2 : off + 2 ≤ 98) (hoff4 : off + 4 ≤ 100)
    (heven : off % 2 = 0) (hw16 : BitVec 16) (hlh : lHalf p off = hw16) (hrvc_w : isRVC hw16 = true)
    (rd rs2 : Reg) (inst : instruction)
    (hinst : inst = .Make_instruction_C (.C_MV (.Regidx rd, .Regidx rs2)))
    (hdec : (ext_decode_compressed hw16).run m = .ok inst m)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base 100) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < 98, s.mem (base + BitVec.ofNat 64 i) = linkedByte p i)
    (himgRead : ∀ q, Within base.toNat 98 q → canRead q 1 = true)
    (hpad : canRead (base + 98#64) 1 = true ∧ canRead (base + 99#64) 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuPut (cpuAdvance s 2) rd (s.reg rs2)) := by
  have hpc2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 base hba hwin off (by omega) heven
  have hread2 : readValue s.mem s.pc 2 = hw16 := by rw [hpc, img_read2 himg off hoff2, hlh]
  let exp : instruction := .Make_instruction_R (.RTYPE (.Regidx rs2, zreg, .Regidx rd, .ADD))
  let next := setNextPC m (cpuAdvance s 2).pc
  have hexpand : (executeSupported inst).run next = .ok (.ExecuteAs exp) next := by
    subst hinst; rfl
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next rd (s.reg rs2)) := by
    have hz : zreg = .Regidx 0#5 := rfl
    have h0 : s.reg 0#5 = 0#64 := rfl
    have he := exec_RTYPE next s (hagree.regs.next (cpuAdvance s 2).pc) rs2 0#5 rd .ADD
    simpa [exp, hz, h0] using he
  obtain ⟨m', hm', hb', hag'⟩ :=
    retire_gpr_expanded m s hagree hboard 2 inst exp rd (s.reg rs2) hexpand hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hpc2
    (by rw [hpc]; exact hwin.offset (k := off) (size := 2) (by omega))
    (fun _ => by rw [hpc]; exact hwin.offset (k := off) (size := 4) hoff4)
    (fun _ => by rw [hpc]; exact fetch_map_100 base himgRead hpad hwin off 2 (by omega))
    (fun _ => by rw [hpc]; exact fetch_map_100 base himgRead hpad hwin off 4 hoff4)
    hw16 hread2 hrvc_w inst hdec hm', hb', hag'⟩

private theorem step_cli_reg {canRead : Addr → Nat → Bool} (p : Preset)
    (m : SailMachine) (s : CPU) (base : Addr) (off : Nat) (hoff2 : off + 2 ≤ 98) (hoff4 : off + 4 ≤ 100)
    (heven : off % 2 = 0) (hw16 : BitVec 16) (hlh : lHalf p off = hw16) (hrvc_w : isRVC hw16 = true)
    (imm6 : BitVec 6) (rd : Reg) (inst : instruction)
    (hinst : inst = .Make_instruction_C (.C_LI (imm6, .Regidx rd)))
    (hdec : (ext_decode_compressed hw16).run m = .ok inst m)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base 100) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < 98, s.mem (base + BitVec.ofNat 64 i) = linkedByte p i)
    (himgRead : ∀ q, Within base.toNat 98 q → canRead q 1 = true)
    (hpad : canRead (base + 98#64) 1 = true ∧ canRead (base + 99#64) 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuPut (cpuAdvance s 2) rd (imm6.signExtend 64)) := by
  have hpc2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 base hba hwin off (by omega) heven
  have hread2 : readValue s.mem s.pc 2 = hw16 := by rw [hpc, img_read2 himg off hoff2, hlh]
  let exp : instruction := .Make_instruction_I (.ITYPE (imm6.signExtend 12, zreg, .Regidx rd, .ADDI))
  let next := setNextPC m (cpuAdvance s 2).pc
  have hexpand : (executeSupported inst).run next = .ok (.ExecuteAs exp) next := by
    subst hinst
    dsimp only [executeSupported, executeScalar, exp]
    simp [sign_extend, Sail.BitVec.signExtend]
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next rd (imm6.signExtend 64)) := by
    have hr1 := hagree.regs.next (cpuAdvance s 2).pc
    have hse_all : ∀ x : BitVec 6, (x.signExtend 12 : BitVec 12).signExtend 64 = x.signExtend 64 := by
      decide
    have hse := hse_all imm6
    have hz : zreg = .Regidx 0#5 := rfl
    have h0 : s.reg 0#5 = 0#64 := rfl
    simpa [exp, hz, hse, h0] using exec_ITYPE next s hr1 (imm6.signExtend 12) 0#5 rd .ADDI
  obtain ⟨m', hm', hb', hag'⟩ :=
    retire_gpr_expanded m s hagree hboard 2 inst exp rd (imm6.signExtend 64) hexpand hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hpc2
    (by rw [hpc]; exact hwin.offset (k := off) (size := 2) (by omega))
    (fun _ => by rw [hpc]; exact hwin.offset (k := off) (size := 4) hoff4)
    (fun _ => by rw [hpc]; exact fetch_map_100 base himgRead hpad hwin off 2 (by omega))
    (fun _ => by rw [hpc]; exact fetch_map_100 base himgRead hpad hwin off 4 hoff4)
    hw16 hread2 hrvc_w inst hdec hm', hb', hag'⟩

private theorem step_caddi_m1 {canRead : Addr → Nat → Bool} (p : Preset)
    (m : SailMachine) (s : CPU) (base : Addr) (off : Nat) (hoff2 : off + 2 ≤ 98) (hoff4 : off + 4 ≤ 100)
    (heven : off % 2 = 0) (hw16 : BitVec 16) (hlh : lHalf p off = hw16) (hrvc_w : isRVC hw16 = true)
    (rd : Reg) (inst : instruction)
    (hinst : inst = .Make_instruction_C (.C_ADDI (0x3f#6, .Regidx rd)))
    (hdec : (ext_decode_compressed hw16).run m = .ok inst m)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base 100) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < 98, s.mem (base + BitVec.ofNat 64 i) = linkedByte p i)
    (himgRead : ∀ q, Within base.toNat 98 q → canRead q 1 = true)
    (hpad : canRead (base + 98#64) 1 = true ∧ canRead (base + 99#64) 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuPut (cpuAdvance s 2) rd (s.reg rd + 0xffffffffffffffff#64)) := by
  have hpc2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 base hba hwin off (by omega) heven
  have hread2 : readValue s.mem s.pc 2 = hw16 := by rw [hpc, img_read2 himg off hoff2, hlh]
  let exp : instruction := .Make_instruction_I (.ITYPE (0xfff#12, .Regidx rd, .Regidx rd, .ADDI))
  let next := setNextPC m (cpuAdvance s 2).pc
  have hexpand : (executeSupported inst).run next = .ok (.ExecuteAs exp) next := by
    subst hinst
    dsimp only [executeSupported, executeScalar, exp]
    have hse1 : ((0x3f#6 : BitVec 6).signExtend 12 : BitVec 12) = 0xfff#12 := by decide
    simp [sign_extend, Sail.BitVec.signExtend, hse1]
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next rd (s.reg rd + 0xffffffffffffffff#64)) := by
    have hr1 := hagree.regs.next (cpuAdvance s 2).pc
    have hse2 : (0xfff#12 : BitVec 12).signExtend 64 = 0xffffffffffffffff#64 := by decide
    simpa [exp, hse2] using exec_ITYPE next s hr1 0xfff#12 rd rd .ADDI
  obtain ⟨m', hm', hb', hag'⟩ :=
    retire_gpr_expanded m s hagree hboard 2 inst exp rd (s.reg rd + 0xffffffffffffffff#64) hexpand hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hpc2
    (by rw [hpc]; exact hwin.offset (k := off) (size := 2) (by omega))
    (fun _ => by rw [hpc]; exact hwin.offset (k := off) (size := 4) hoff4)
    (fun _ => by rw [hpc]; exact fetch_map_100 base himgRead hpad hwin off 2 (by omega))
    (fun _ => by rw [hpc]; exact fetch_map_100 base himgRead hpad hwin off 4 hoff4)
    hw16 hread2 hrvc_w inst hdec hm', hb', hag'⟩

private theorem step_li_17 {canRead : Addr → Nat → Bool} (p : Preset)
    (m : SailMachine) (s : CPU) (base : Addr) (off : Nat) (hoff : off + 4 ≤ 98)
    (heven : off % 2 = 0)
    (hlw_main : lWord .mainnet off = 0x24000893#32)
    (hlw_min : lWord .minimal off = 0x14800893#32)
    (hnrvc_w : isRVC (lHalf p off) = false)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base 100) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < 98, s.mem (base + BitVec.ofNat 64 i) = linkedByte p i)
    (himgRead : ∀ q, Within base.toNat 98 q → canRead q 1 = true)
    (hpad : canRead (base + 98#64) 1 = true ∧ canRead (base + 99#64) 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some (i06 p)) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s (i06 p)) := by
  have hpc2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 base hba hwin off (by omega) heven
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, img_read2 himg off (by omega), hnrvc_w]
  have hret := retire_gpr m s hagree hboard 4 (i06 p) 17#5
    ((BitVec.ofNat 12 (blockNodeSize p)).signExtend 64) (by
      have hrg := hagree.regs.next (cpuAdvance s 4).pc
      have he := exec_ITYPE (setNextPC m (cpuAdvance s 4).pc) s hrg
        (BitVec.ofNat 12 (blockNodeSize p)) 0#5 17#5 .ADDI
      have h0 : s.reg 0#5 = 0#64 := rfl
      simpa [i06, h0] using he)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  cases p
  · have hread4 : readValue s.mem s.pc 4 = 0x24000893#32 := by rw [hpc, img_read4 himg off hoff, hlw_main]
    refine ⟨m', stepScalar_base m m' s hagree hboard hpc2
      (by rw [hpc]; exact hwin.offset (k := off) (size := 4) (by omega))
      (fun _ => by rw [hpc]; exact fetch_map_100 base himgRead hpad hwin off 4 (by omega))
      (fun _ => by rw [hpc]; exact fetch_map_100 base himgRead hpad hwin off 2 (by omega))
      (fun _ => by rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]; exact fetch_map_100 base himgRead hpad hwin (off + 2) 2 (by omega))
      0x24000893#32 hread4 hnrvc (i06 .mainnet) (dec_06_main m hboard) hm', hb', ?_⟩
    rw [cpuStep_06]; exact hag'
  · have hread4 : readValue s.mem s.pc 4 = 0x14800893#32 := by rw [hpc, img_read4 himg off hoff, hlw_min]
    refine ⟨m', stepScalar_base m m' s hagree hboard hpc2
      (by rw [hpc]; exact hwin.offset (k := off) (size := 4) (by omega))
      (fun _ => by rw [hpc]; exact fetch_map_100 base himgRead hpad hwin off 4 (by omega))
      (fun _ => by rw [hpc]; exact fetch_map_100 base himgRead hpad hwin off 2 (by omega))
      (fun _ => by rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]; exact fetch_map_100 base himgRead hpad hwin (off + 2) 2 (by omega))
      0x14800893#32 hread4 hnrvc (i06 .minimal) (dec_06_min m hboard) hm', hb', ?_⟩
    rw [cpuStep_06]; exact hag'

private theorem step_mul_low {canRead : Addr → Nat → Bool} (p : Preset)
    (m : SailMachine) (s : CPU) (base : Addr) (off : Nat) (hoff : off + 4 ≤ 98)
    (heven : off % 2 = 0) (hw32 : BitVec 32) (hlw : lWord p off = hw32)
    (hnrvc_w : isRVC (lHalf p off) = false)
    (rs1 : Reg) (inst : instruction)
    (hinst : inst = .Make_instruction_M (.MUL (.Regidx 17#5, .Regidx rs1, .Regidx 17#5,
      { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed })))
    (hdec : (ext_decode hw32).run m = .ok inst m)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base 100) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < 98, s.mem (base + BitVec.ofNat 64 i) = linkedByte p i)
    (himgRead : ∀ q, Within base.toNat 98 q → canRead q 1 = true)
    (hpad : canRead (base + 98#64) 1 = true ∧ canRead (base + 99#64) 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuPut (cpuAdvance s 4) 17#5
        (BitVec.ofNat 64 (((s.reg rs1).toNat * (s.reg 17#5).toNat) % 2 ^ 64))) := by
  have hpc2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 base hba hwin off (by omega) heven
  have hread4 : readValue s.mem s.pc 4 = hw32 := by rw [hpc, img_read4 himg off hoff, hlw]
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, img_read2 himg off (by omega), hnrvc_w]
  have hret := retire_gpr m s hagree hboard 4 inst 17#5
    (BitVec.ofNat 64 (((s.reg rs1).toNat * (s.reg 17#5).toNat) % 2 ^ 64)) (by
      have he := exec_MUL_run (setNextPC m (cpuAdvance s 4).pc) s
        (hagree.regs.next (cpuAdvance s 4).pc) 17#5 rs1 17#5
        { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed }
      rw [mult_signed_low] at he
      simpa [hinst] using he)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  refine ⟨m', stepScalar_base m m' s hagree hboard hpc2
    (by rw [hpc]; exact hwin.offset (k := off) (size := 4) (by omega))
    (fun _ => by rw [hpc]; exact fetch_map_100 base himgRead hpad hwin off 4 (by omega))
    (fun _ => by rw [hpc]; exact fetch_map_100 base himgRead hpad hwin off 2 (by omega))
    (fun _ => by rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]; exact fetch_map_100 base himgRead hpad hwin (off + 2) 2 (by omega))
    hw32 hread4 hnrvc inst hdec hm', hb', hag'⟩

private theorem step_add_12 {canRead : Addr → Nat → Bool} (p : Preset)
    (m : SailMachine) (s : CPU) (base : Addr) (off : Nat) (hoff : off + 4 ≤ 98)
    (heven : off % 2 = 0) (hlw : lWord p off = 0x01180633#32)
    (hnrvc_w : isRVC (lHalf p off) = false)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base 100) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < 98, s.mem (base + BitVec.ofNat 64 i) = linkedByte p i)
    (himgRead : ∀ q, Within base.toNat 98 q → canRead q 1 = true)
    (hpad : canRead (base + 98#64) 1 = true ∧ canRead (base + 99#64) 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some i0e) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i0e) := by
  have hpc2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 base hba hwin off (by omega) heven
  have hread4 : readValue s.mem s.pc 4 = 0x01180633#32 := by rw [hpc, img_read4 himg off hoff, hlw]
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, img_read2 himg off (by omega), hnrvc_w]
  have hret := retire_gpr m s hagree hboard 4 i0e 12#5 (s.reg 16#5 + s.reg 17#5)
    (exec_RTYPE (setNextPC m (cpuAdvance s 4).pc) s (hagree.regs.next (cpuAdvance s 4).pc) 17#5 16#5 12#5 .ADD)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  refine ⟨m', stepScalar_base m m' s hagree hboard hpc2
    (by rw [hpc]; exact hwin.offset (k := off) (size := 4) (by omega))
    (fun _ => by rw [hpc]; exact fetch_map_100 base himgRead hpad hwin off 4 (by omega))
    (fun _ => by rw [hpc]; exact fetch_map_100 base himgRead hpad hwin off 2 (by omega))
    (fun _ => by rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]; exact fetch_map_100 base himgRead hpad hwin (off + 2) 2 (by omega))
    0x01180633#32 hread4 hnrvc i0e (dec_0e m hboard) hm', hb', ?_⟩
  rw [cpuStep_0e]; exact hag'

private theorem step_1a {canRead : Addr → Nat → Bool} (p : Preset)
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base 100) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < 98, s.mem (base + BitVec.ofNat 64 i) = linkedByte p i)
    (himgRead : ∀ q, Within base.toNat 98 q → canRead q 1 = true)
    (hpad : canRead (base + 98#64) 1 = true ∧ canRead (base + 99#64) 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 0x1a) :
    ∃ m', stepScalar.run m = .ok (some i1a) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i1a) := by
  have hpc2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 base hba hwin 0x1a (by decide) (by decide)
  have hread4 : readValue s.mem s.pc 4 = 0x02f70c63#32 := by rw [hpc, img_read4 himg 0x1a (by decide), lw_1a]
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by rw [hpc, img_read2 himg 0x1a (by decide), not_rvc_1a]
  have himm : ((0x38#13 : BitVec 13).signExtend 64) = 0x38#64 := by decide
  have hret := retire_branch m s hagree hboard 4 i1a
    (decide (s.reg 14#5 = s.reg 15#5)) (s.pc + 0x38#64) (by
      have hbd := hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 4).pc)
      have hrg := hagree.regs.next (cpuAdvance s 4).pc
      have hexec := run_BTYPE_BEQ (setNextPC m (cpuAdvance s 4).pc) s hrg hbd 14#5 15#5 0x38#13 (by decide) hpc2
      simpa [i1a, himm] using hexec)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  refine ⟨m', stepScalar_base m m' s hagree hboard hpc2
    (by rw [hpc]; exact hwin.offset (k := 0x1a) (size := 4) (by decide))
    (fun _ => by rw [hpc]; exact fetch_map_100 base himgRead hpad hwin 0x1a 4 (by decide))
    (fun _ => by rw [hpc]; exact fetch_map_100 base himgRead hpad hwin 0x1a 2 (by decide))
    (fun _ => by rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]; exact fetch_map_100 base himgRead hpad hwin 0x1c 2 (by decide))
    0x02f70c63#32 hread4 hnrvc i1a (dec_1a m hboard) hm', hb', ?_⟩
  rw [cpuStep_1a]
  by_cases hc : s.reg 14#5 = s.reg 15#5
  · simp only [decide_eq_true hc, ↓reduceIte] at hag'; simp only [hc, ↓reduceIte]; exact hag'
  · simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte] at hag'; simp only [hc, ↓reduceIte]; exact hag'

private theorem step_36 {canRead : Addr → Nat → Bool} (p : Preset)
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base 100) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < 98, s.mem (base + BitVec.ofNat 64 i) = linkedByte p i)
    (himgRead : ∀ q, Within base.toNat 98 q → canRead q 1 = true)
    (hpad : canRead (base + 98#64) 1 = true ∧ canRead (base + 99#64) 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 0x36) :
    ∃ m', stepScalar.run m = .ok (some i36) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i36) := by
  have hpc2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 base hba hwin 0x36 (by decide) (by decide)
  have hread2 : readValue s.mem s.pc 2 = 0xf3e5#16 := by rw [hpc, img_read2 himg 0x36 (by decide), lh_36]
  let exp : instruction := .Make_instruction_B (.BTYPE (0x1fe0#13, zreg, .Regidx 15#5, .BNE))
  let next := setNextPC m (cpuAdvance s 2).pc
  have hexpand : (executeSupported i36).run next = .ok (.ExecuteAs exp) next := by
    dsimp only [executeSupported, executeScalar, i36, exp]
    simp [creg2reg_idx]
    decide
  have hexec : (executeSupported exp).run next = .ok (.Retire_Success ())
      (if decide (s.reg 15#5 ≠ 0#64) then setNextPC next (s.pc + 0xffffffffffffffe0#64) else next) := by
    have hb1 := hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 2).pc)
    have hr1 := hagree.regs.next (cpuAdvance s 2).pc
    have he := run_BTYPE_BNE next s hr1 hb1 15#5 0#5 0x1fe0#13 (by decide) hpc2
    have h0 : s.reg 0#5 = 0#64 := rfl
    have hse : (0x1fe0#13 : BitVec 13).signExtend 64 = 0xffffffffffffffe0#64 := by decide
    have hz : zreg = .Regidx 0#5 := rfl
    simp only [exp, hz]; rw [hse, h0] at he
    by_cases hc : s.reg 15#5 ≠ 0#64
    · simp only [decide_eq_true hc, ↓reduceIte]; simp only [eq_true hc, ite_true] at he; exact he
    · simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]; simp only [eq_false hc, ite_false] at he; exact he
  obtain ⟨m', hm', hb', hag'⟩ :=
    retire_branch_expanded m s hagree hboard 2 i36 exp (decide (s.reg 15#5 ≠ 0#64)) (s.pc + 0xffffffffffffffe0#64)
      hexpand hexec
  refine ⟨m', stepScalar_rvc m m' s hagree hboard hpc2
    (by rw [hpc]; exact hwin.offset (k := 0x36) (size := 2) (by decide))
    (fun _ => by rw [hpc]; exact hwin.offset (k := 0x36) (size := 4) (by decide))
    (fun _ => by rw [hpc]; exact fetch_map_100 base himgRead hpad hwin 0x36 2 (by decide))
    (fun _ => by rw [hpc]; exact fetch_map_100 base himgRead hpad hwin 0x36 4 (by decide))
    0xf3e5#16 hread2 (by decide) i36 (dec_36 m hboard) hm', hb', ?_⟩
  rw [cpuStep_36]
  by_cases hc : s.reg 15#5 ≠ 0#64
  · simp only [decide_eq_true hc, ↓reduceIte] at hag'; simp only [eq_true hc, ↓reduceIte]; exact hag'
  · simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte] at hag'; simp only [eq_false hc, ↓reduceIte]; exact hag'

private theorem step_cbeqz_reg {canRead : Addr → Nat → Bool} (p : Preset)
    (m : SailMachine) (s : CPU) (base : Addr) (off : Nat) (hoff2 : off + 2 ≤ 98) (hoff4 : off + 4 ≤ 100)
    (heven : off % 2 = 0) (hw16 : BitVec 16) (hlh : lHalf p off = hw16) (hrvc_w : isRVC hw16 = true)
    (imm8 : BitVec 8) (crs : BitVec 3) (rs : Reg)
    (hc_reg : creg2reg_idx (.Cregidx crs) = .Regidx rs)
    (imm13 : BitVec 13) (himm13 : sign_extend (m := 13) (imm8 +++ 0#1) = imm13)
    (imm64 : BitVec 64) (himm64 : imm13.signExtend 64 = imm64)
    (himm2 : imm64.toNat % 2 = 0)
    (inst : instruction) (hinst : inst = .Make_instruction_C (.C_BEQZ (imm8, .Cregidx crs)))
    (hdec : (ext_decode_compressed hw16).run m = .ok inst m)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base 100) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < 98, s.mem (base + BitVec.ofNat 64 i) = linkedByte p i)
    (himgRead : ∀ q, Within base.toNat 98 q → canRead q 1 = true)
    (hpad : canRead (base + 98#64) 1 = true ∧ canRead (base + 99#64) 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (if s.reg rs = 0#64 then { s with pc := s.pc + imm64 } else cpuAdvance s 2) := by
  have hpc2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 base hba hwin off (by omega) heven
  have hread2 : readValue s.mem s.pc 2 = hw16 := by rw [hpc, img_read2 himg off hoff2, hlh]
  let exp : instruction := .Make_instruction_B (.BTYPE (imm13, zreg, .Regidx rs, .BEQ))
  let next := setNextPC m (cpuAdvance s 2).pc
  have hexpand : (executeSupported inst).run next = .ok (.ExecuteAs exp) next := by
    subst hinst
    dsimp only [executeSupported, executeScalar, exp]
    simp [hc_reg, himm13]
  have hexec : (executeSupported exp).run next = .ok (.Retire_Success ())
      (if decide (s.reg rs = 0#64) then setNextPC next (s.pc + imm64) else next) := by
    have hb1 := hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 2).pc)
    have hr1 := hagree.regs.next (cpuAdvance s 2).pc
    have he := run_BTYPE_BEQ next s hr1 hb1 rs 0#5 imm13 (himm64 ▸ himm2) hpc2
    have h0 : s.reg 0#5 = 0#64 := rfl
    have hz : zreg = .Regidx 0#5 := rfl
    simp only [exp, hz]; rw [himm64] at he
    have heq_cond : (s.reg rs = s.reg 0#5) ↔ (s.reg rs = 0#64) := by rw [h0]
    by_cases hc : s.reg rs = 0#64
    · simp only [hc, decide_true, ↓reduceIte]; simpa [heq_cond.mpr hc] using he
    · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte]; simpa [mt heq_cond.mp hc] using he
  obtain ⟨m', hm', hb', hag'⟩ :=
    retire_branch_expanded m s hagree hboard 2 inst exp (decide (s.reg rs = 0#64)) (s.pc + imm64)
      hexpand hexec
  refine ⟨m', stepScalar_rvc m m' s hagree hboard hpc2
    (by rw [hpc]; exact hwin.offset (k := off) (size := 2) (by omega))
    (fun _ => by rw [hpc]; exact hwin.offset (k := off) (size := 4) hoff4)
    (fun _ => by rw [hpc]; exact fetch_map_100 base himgRead hpad hwin off 2 (by omega))
    (fun _ => by rw [hpc]; exact fetch_map_100 base himgRead hpad hwin off 4 hoff4)
    hw16 hread2 hrvc_w inst hdec hm', hb', ?_⟩
  by_cases hc : s.reg rs = 0#64
  · simp only [decide_eq_true hc, ↓reduceIte] at hag'; simp only [hc, ↓reduceIte]; exact hag'
  · simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte] at hag'; simp only [hc, ↓reduceIte]; exact hag'

private theorem step_42 {canRead : Addr → Nat → Bool} (p : Preset)
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base 100) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < 98, s.mem (base + BitVec.ofNat 64 i) = linkedByte p i)
    (himgRead : ∀ q, Within base.toNat 98 q → canRead q 1 = true)
    (hpad : canRead (base + 98#64) 1 = true ∧ canRead (base + 99#64) 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 0x42) :
    ∃ m', stepScalar.run m = .ok (some i42) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i42) := by
  have hpc2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 base hba hwin 0x42 (by decide) (by decide)
  have hread4 : readValue s.mem s.pc 4 = 0x00a6d713#32 := by rw [hpc, img_read4 himg 0x42 (by decide), lw_42]
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by rw [hpc, img_read2 himg 0x42 (by decide), not_rvc_42]
  have hret := retire_gpr m s hagree hboard 4 i42 14#5 (s.reg 13#5 >>> 10)
    (exec_SHIFTIOP (setNextPC m (cpuAdvance s 4).pc) s (hagree.regs.next (cpuAdvance s 4).pc) 10#6 13#5 14#5 .SRLI)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  refine ⟨m', stepScalar_base m m' s hagree hboard hpc2
    (by rw [hpc]; exact hwin.offset (k := 0x42) (size := 4) (by decide))
    (fun _ => by rw [hpc]; exact fetch_map_100 base himgRead hpad hwin 0x42 4 (by decide))
    (fun _ => by rw [hpc]; exact fetch_map_100 base himgRead hpad hwin 0x42 2 (by decide))
    (fun _ => by rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]; exact fetch_map_100 base himgRead hpad hwin 0x44 2 (by decide))
    0x00a6d713#32 hread4 hnrvc i42 (dec_42 m hboard) hm', hb', ?_⟩
  rw [cpuStep_42]; exact hag'

private theorem step_4c {canRead : Addr → Nat → Bool} (p : Preset)
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base 100) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < 98, s.mem (base + BitVec.ofNat 64 i) = linkedByte p i)
    (himgRead : ∀ q, Within base.toNat 98 q → canRead q 1 = true)
    (hpad : canRead (base + 98#64) 1 = true ∧ canRead (base + 99#64) 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 0x4c) :
    ∃ m', stepScalar.run m = .ok (some i4c) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i4c) := by
  have hpc2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 base hba hwin 0x4c (by decide) (by decide)
  have hread4 : readValue s.mem s.pc 4 = 0x00d76963#32 := by rw [hpc, img_read4 himg 0x4c (by decide), lw_4c]
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by rw [hpc, img_read2 himg 0x4c (by decide), not_rvc_4c]
  have himm : ((0x12#13 : BitVec 13).signExtend 64) = 0x12#64 := by decide
  have hret := retire_branch m s hagree hboard 4 i4c
    (decide ((s.reg 14#5).toNat < (s.reg 13#5).toNat)) (s.pc + 0x12#64) (by
      have hbd := hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 4).pc)
      have hrg := hagree.regs.next (cpuAdvance s 4).pc
      have hexec := run_BTYPE_BLTU (setNextPC m (cpuAdvance s 4).pc) s hrg hbd 14#5 13#5 0x12#13 (by decide) hpc2
      simpa [i4c, himm] using hexec)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  refine ⟨m', stepScalar_base m m' s hagree hboard hpc2
    (by rw [hpc]; exact hwin.offset (k := 0x4c) (size := 4) (by decide))
    (fun _ => by rw [hpc]; exact fetch_map_100 base himgRead hpad hwin 0x4c 4 (by decide))
    (fun _ => by rw [hpc]; exact fetch_map_100 base himgRead hpad hwin 0x4c 2 (by decide))
    (fun _ => by rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]; exact fetch_map_100 base himgRead hpad hwin 0x4e 2 (by decide))
    0x00d76963#32 hread4 hnrvc i4c (dec_4c m hboard) hm', hb', ?_⟩
  rw [cpuStep_4c]
  by_cases hc : (s.reg 14#5).toNat < (s.reg 13#5).toNat
  · simp only [decide_eq_true hc, ↓reduceIte] at hag'; simp only [hc, ↓reduceIte]; exact hag'
  · simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte] at hag'; simp only [hc, ↓reduceIte]; exact hag'

private theorem step_58 {canRead : Addr → Nat → Bool} (p : Preset)
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base 100) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < 98, s.mem (base + BitVec.ofNat 64 i) = linkedByte p i)
    (himgRead : ∀ q, Within base.toNat 98 q → canRead q 1 = true)
    (hpad : canRead (base + 98#64) 1 = true ∧ canRead (base + 99#64) 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 0x58) :
    ∃ m', stepScalar.run m = .ok (some i58) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i58) := by
  have hpc2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 base hba hwin 0x58 (by decide) (by decide)
  have hread4 : readValue s.mem s.pc 4 = 0x02b00513#32 := by rw [hpc, img_read4 himg 0x58 (by decide), lw_58]
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by rw [hpc, img_read2 himg 0x58 (by decide), not_rvc_58]
  have hret := retire_gpr m s hagree hboard 4 i58 10#5 43#64 (by
    have hrg := hagree.regs.next (cpuAdvance s 4).pc
    have he := exec_ITYPE (setNextPC m (cpuAdvance s 4).pc) s hrg 43#12 0#5 10#5 .ADDI
    have h0 : s.reg 0#5 = 0#64 := rfl
    have hse : (43#12 : BitVec 12).signExtend 64 = 43#64 := by decide
    simpa [i58, h0, hse] using he)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  refine ⟨m', stepScalar_base m m' s hagree hboard hpc2
    (by rw [hpc]; exact hwin.offset (k := 0x58) (size := 4) (by decide))
    (fun _ => by rw [hpc]; exact fetch_map_100 base himgRead hpad hwin 0x58 4 (by decide))
    (fun _ => by rw [hpc]; exact fetch_map_100 base himgRead hpad hwin 0x58 2 (by decide))
    (fun _ => by rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]; exact fetch_map_100 base himgRead hpad hwin 0x5a 2 (by decide))
    0x02b00513#32 hread4 hnrvc i58 (dec_58 m hboard) hm', hb', ?_⟩
  rw [cpuStep_58]; exact hag'

private theorem step_ret_at {canRead : Addr → Nat → Bool} (p : Preset)
    (m : SailMachine) (s : CPU) (base : Addr) (off : Nat) (hoff2 : off + 2 ≤ 98) (hoff4 : off + 4 ≤ 100)
    (heven : off % 2 = 0) (hlh : lHalf p off = 0x8082#16)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base 100) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < 98, s.mem (base + BitVec.ofNat 64 i) = linkedByte p i)
    (himgRead : ∀ q, Within base.toNat 98 q → canRead q 1 = true)
    (hpad : canRead (base + 98#64) 1 = true ∧ canRead (base + 99#64) 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hra2 : (s.reg 1#5).toNat % 2 = 0) :
    ∃ m', stepScalar.run m = .ok (some iRet) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iRet) := by
  have hpc2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 base hba hwin off (by omega) heven
  have hread2 : readValue s.mem s.pc 2 = 0x8082#16 := by rw [hpc, img_read2 himg off hoff2, hlh]
  let exp : instruction := .Make_instruction_J (.JALR (0#12, .Regidx 1#5, zreg))
  let next := setNextPC m (cpuAdvance s 2).pc
  have hexpand : (executeSupported iRet).run next = .ok (.ExecuteAs exp) next := rfl
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr (setNextPC next (s.reg 1#5)) 0#5 (cpuAdvance s 2).pc) := by
    have hb1 := hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 2).pc)
    have hr1 := hagree.regs.next (cpuAdvance s 2).pc
    have hlink : next.regs.get? .nextPC = some (cpuAdvance s 2).pc := lookup_setNextPC m (cpuAdvance s 2).pc
    have he := run_JALR_zero next s hr1 hb1 1#5 0#5 (cpuAdvance s 2).pc hlink hra2
    have hz : zreg = .Regidx 0#5 := rfl
    simpa [exp, hz, BitVec.add_zero] using he
  obtain ⟨m', hm', hb', hag'⟩ :=
    retire_jump_expanded m s hagree hboard 2 iRet exp (s.reg 1#5) hexpand hexec
  refine ⟨m', stepScalar_rvc m m' s hagree hboard hpc2
    (by rw [hpc]; exact hwin.offset (k := off) (size := 2) (by omega))
    (fun _ => by rw [hpc]; exact hwin.offset (k := off) (size := 4) hoff4)
    (fun _ => by rw [hpc]; exact fetch_map_100 base himgRead hpad hwin off 2 (by omega))
    (fun _ => by rw [hpc]; exact fetch_map_100 base himgRead hpad hwin off 4 hoff4)
    0x8082#16 hread2 (by decide) iRet (dec_ret m hboard) hm', hb', ?_⟩
  rw [cpuStep_ret]; exact hag'

/-! ## Reference Access / Step Projections -/

private def loopAccesses (m : Lantern.Reference.Memory) (a : Args) : Nat → Nat → List DataAccess
  | 0, _ => []
  | fuel + 1, cur =>
      [⟨false, addr (blockNodeAddr a.preset m a cur + BLOCK_NODE_PARENT), 8⟩] ++
      if nodeParent a.preset m a cur = NODE_NONE then []
      else
        let par := nodeParent a.preset m a cur
        [⟨false, addr (blockNodeAddr a.preset m a cur + BLOCK_NODE_PARENT_PAYLOAD), 8⟩,
         ⟨false, addr (a.store + STORE_BLOCKS_OFFSET), 8⟩] ++
        if nodeParentPayload a.preset m a cur = PAYLOAD_STATUS_FULL then
          [⟨false, addr (blockNodeAddr a.preset m a par + BLOCK_NODE_PAYLOAD_VERIFIED), 8⟩] ++
          if nodePayloadVerified a.preset m a par = 0 then []
          else [⟨false, addr (blockNodeAddr a.preset m a par + BLOCK_NODE_GAS_LIMIT), 8⟩]
        else loopAccesses m a fuel par

private def loopSteps (m : Lantern.Reference.Memory) (a : Args) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, cur =>
      if nodeParent a.preset m a cur = NODE_NONE then 6
      else
        let par := nodeParent a.preset m a cur
        if nodeParentPayload a.preset m a cur = PAYLOAD_STATUS_FULL then
          if nodePayloadVerified a.preset m a par = 0 then 15
          else
            let p := nodeGasLimit a.preset m a par
            let sub_extra := if p / 1024 = 0 then 0 else 1
            let lim := p + saturatingSub1 (p / 1024)
            if lim < 2 ^ 64 then 22 + sub_extra else 20 + sub_extra
        else 11 + loopSteps m a fuel par

private def expectedAccesses (m : Lantern.Reference.Memory) (a : Args) : List DataAccess :=
  [⟨false, addr (a.store + STORE_BLOCKS_OFFSET), 8⟩,
   ⟨false, addr (blockNodeAddr a.preset m a a.node + BLOCK_NODE_GAS_LIMIT), 8⟩] ++
  loopAccesses m a (a.node + 1) a.node

private def expectedSteps (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  6 + loopSteps m a (a.node + 1) a.node

def stepBound (_ : Lantern.Reference.Memory) (a : Args) : Nat :=
  11 * a.node + 29

private theorem loopAccesses_fuel_ge {m : Lantern.Reference.Memory} {a : Args}
    (hent : spec.entry m a) :
    ∀ cur, cur < blocksCount m a → ∀ f1 f2, cur < f1 → cur < f2 →
      loopAccesses m a f1 cur = loopAccesses m a f2 cur := by
  intro cur
  induction cur using Nat.strongRecOn with
  | ind cur ih =>
    intro hcur f1 f2 hf1 hf2
    obtain ⟨f1', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : f1 ≠ 0)
    obtain ⟨f2', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : f2 ≠ 0)
    unfold loopAccesses
    by_cases hpar_none : nodeParent a.preset m a cur = NODE_NONE
    · simp only [hpar_none, ↓reduceIte]
    · have hpar_lt : nodeParent a.preset m a cur < cur := hent.2.2.2.2.2.2 cur hcur hpar_none
      have hpar_cnt : nodeParent a.preset m a cur < blocksCount m a := Nat.lt_trans hpar_lt hcur
      simp only [hpar_none, ↓reduceIte]
      by_cases hpp : nodeParentPayload a.preset m a cur = PAYLOAD_STATUS_FULL
      · simp only [hpp, ↓reduceIte]
      · simp only [hpp, ↓reduceIte]
        rw [ih _ hpar_lt hpar_cnt f1' f2' (by omega) (by omega)]

private theorem loopSteps_fuel_ge {m : Lantern.Reference.Memory} {a : Args}
    (hent : spec.entry m a) :
    ∀ cur, cur < blocksCount m a → ∀ f1 f2, cur < f1 → cur < f2 →
      loopSteps m a f1 cur = loopSteps m a f2 cur := by
  intro cur
  induction cur using Nat.strongRecOn with
  | ind cur ih =>
    intro hcur f1 f2 hf1 hf2
    obtain ⟨f1', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : f1 ≠ 0)
    obtain ⟨f2', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : f2 ≠ 0)
    unfold loopSteps
    by_cases hpar_none : nodeParent a.preset m a cur = NODE_NONE
    · simp only [hpar_none, ↓reduceIte]
    · have hpar_lt : nodeParent a.preset m a cur < cur := hent.2.2.2.2.2.2 cur hcur hpar_none
      have hpar_cnt : nodeParent a.preset m a cur < blocksCount m a := Nat.lt_trans hpar_lt hcur
      simp only [hpar_none, ↓reduceIte]
      by_cases hpp : nodeParentPayload a.preset m a cur = PAYLOAD_STATUS_FULL
      · simp only [hpp, ↓reduceIte]
      · simp only [hpp, ↓reduceIte]
        rw [ih _ hpar_lt hpar_cnt f1' f2' (by omega) (by omega)]

private theorem loopSteps_le {m : Lantern.Reference.Memory} {a : Args}
    (hent : spec.entry m a) :
    ∀ cur, cur < blocksCount m a → ∀ fuel, cur < fuel →
      loopSteps m a fuel cur ≤ 11 * cur + 23 := by
  intro cur
  induction cur using Nat.strongRecOn with
  | ind cur ih =>
    intro hcur fuel hfuel
    obtain ⟨f', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel ≠ 0)
    unfold loopSteps
    by_cases hpar_none : nodeParent a.preset m a cur = NODE_NONE
    · simp only [hpar_none, ↓reduceIte]; omega
    · have hpar_lt : nodeParent a.preset m a cur < cur := hent.2.2.2.2.2.2 cur hcur hpar_none
      have hpar_cnt : nodeParent a.preset m a cur < blocksCount m a := Nat.lt_trans hpar_lt hcur
      simp only [hpar_none, ↓reduceIte]
      by_cases hpp : nodeParentPayload a.preset m a cur = PAYLOAD_STATUS_FULL
      · simp only [hpp, ↓reduceIte]
        by_cases hv : nodePayloadVerified a.preset m a (nodeParent a.preset m a cur) = 0
        · simp only [hv, ↓reduceIte]; omega
        · simp only [hv, ↓reduceIte]
          split <;> split <;> omega
      · simp only [hpp, ↓reduceIte]
        have hih := ih _ hpar_lt hpar_cnt f' (by omega)
        omega

private theorem loopAccesses_writes_false (m : Lantern.Reference.Memory) (a : Args) :
    ∀ fuel cur, ∀ acc ∈ loopAccesses m a fuel cur, acc.write = false := by
  intro fuel
  induction fuel with
  | zero => intro cur acc h; simp [loopAccesses] at h
  | succ fuel ih =>
    intro cur acc h
    unfold loopAccesses at h
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | hrest
    · rfl
    · by_cases hpar_none : nodeParent a.preset m a cur = NODE_NONE
      · simp only [hpar_none, ↓reduceIte] at hrest; cases hrest
      · simp only [hpar_none, ↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hrest
        rcases hrest with (rfl | rfl) | htail
        · rfl
        · rfl
        · by_cases hpp : nodeParentPayload a.preset m a cur = PAYLOAD_STATUS_FULL
          · simp only [hpp, ↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at htail
            rcases htail with rfl | hgl
            · rfl
            · by_cases hv : nodePayloadVerified a.preset m a (nodeParent a.preset m a cur) = 0
              · simp only [hv, ↓reduceIte] at hgl; cases hgl
              · simp only [hv, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hgl
                subst hgl; rfl
          · simp only [hpp, ↓reduceIte] at htail
            exact ih _ acc htail

private theorem expectedAccesses_writes_false (m : Lantern.Reference.Memory) (a : Args) :
    ∀ acc ∈ expectedAccesses m a, acc.write = false := by
  intro acc h
  unfold expectedAccesses at h
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with (rfl | rfl) | hloop
  · rfl
  · rfl
  · exact loopAccesses_writes_false m a _ _ acc hloop

private theorem loopAccesses_readable {m : Lantern.Reference.Memory} {a : Args}
    (hent : spec.entry m a) :
    ∀ fuel cur, cur < blocksCount m a →
      ∀ acc ∈ loopAccesses m a fuel cur, ∀ q ∈ DataAccess.addresses acc, spec.readable m a q := by
  rcases hent with ⟨_, hstore_fit, _, _, hfit_base, _, hpar⟩
  intro fuel
  induction fuel with
  | zero => intro cur _ acc h; simp [loopAccesses] at h
  | succ fuel ih =>
    intro cur hcur acc h q hq
    unfold loopAccesses at h
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | hrest
    · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hq
      obtain ⟨j, hj, rfl⟩ := hq
      refine Or.inr ?_
      have hw := within_of_add hfit_base (off := cur * blockNodeSize a.preset + BLOCK_NODE_PARENT) (by
        have hsz : BLOCK_NODE_PARENT + 8 ≤ blockNodeSize a.preset := by
          unfold BLOCK_NODE_PARENT; cases a.preset <;> decide
        have hmul : (cur + 1) * blockNodeSize a.preset ≤ blocksCount m a * blockNodeSize a.preset :=
          Nat.mul_le_mul_right _ (by omega)
        rw [Nat.succ_mul] at hmul; omega) hj
      simpa [blockNodeAddr, addr_add_always, Nat.add_assoc] using hw
    · by_cases hpar_none : nodeParent a.preset m a cur = NODE_NONE
      · simp only [hpar_none, ↓reduceIte] at hrest; cases hrest
      · have hpar_lt := hpar cur hcur hpar_none
        have hpar_cnt := Nat.lt_trans hpar_lt hcur
        simp only [hpar_none, ↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hrest
        rcases hrest with (rfl | rfl) | htail
        · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hq
          obtain ⟨j, hj, rfl⟩ := hq
          refine Or.inr ?_
          have hw := within_of_add hfit_base (off := cur * blockNodeSize a.preset + BLOCK_NODE_PARENT_PAYLOAD) (by
            have hsz : BLOCK_NODE_PARENT_PAYLOAD + 8 ≤ blockNodeSize a.preset := by
              unfold BLOCK_NODE_PARENT_PAYLOAD; cases a.preset <;> decide
            have hmul : (cur + 1) * blockNodeSize a.preset ≤ blocksCount m a * blockNodeSize a.preset :=
              Nat.mul_le_mul_right _ (by omega)
            rw [Nat.succ_mul] at hmul; omega) hj
          simpa [blockNodeAddr, addr_add_always, Nat.add_assoc] using hw
        · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hq
          obtain ⟨j, hj, rfl⟩ := hq
          refine Or.inl ?_
          have hw := within_of_add hstore_fit (off := STORE_BLOCKS_OFFSET)
            (by unfold STORE_BLOCKS_OFFSET STORE_FIXED CONFIG_SIZE; decide) hj
          simpa [addr_add_always, Nat.add_assoc] using hw
        · by_cases hpp : nodeParentPayload a.preset m a cur = PAYLOAD_STATUS_FULL
          · simp only [hpp, ↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at htail
            rcases htail with rfl | hgl
            · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hq
              obtain ⟨j, hj, rfl⟩ := hq
              refine Or.inr ?_
              have hw := within_of_add hfit_base
                (off := nodeParent a.preset m a cur * blockNodeSize a.preset + BLOCK_NODE_PAYLOAD_VERIFIED) (by
                  have hsz : BLOCK_NODE_PAYLOAD_VERIFIED + 8 ≤ blockNodeSize a.preset := by
                    unfold BLOCK_NODE_PAYLOAD_VERIFIED; cases a.preset <;> decide
                  have hmul : (nodeParent a.preset m a cur + 1) * blockNodeSize a.preset ≤
                      blocksCount m a * blockNodeSize a.preset := Nat.mul_le_mul_right _ (by omega)
                  rw [Nat.succ_mul] at hmul; omega) hj
              simpa [blockNodeAddr, addr_add_always, Nat.add_assoc] using hw
            · by_cases hv : nodePayloadVerified a.preset m a (nodeParent a.preset m a cur) = 0
              · simp only [hv, ↓reduceIte] at hgl; cases hgl
              · simp only [hv, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hgl
                subst hgl
                simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hq
                obtain ⟨j, hj, rfl⟩ := hq
                refine Or.inr ?_
                have hw := within_of_add hfit_base
                  (off := nodeParent a.preset m a cur * blockNodeSize a.preset + BLOCK_NODE_GAS_LIMIT) (by
                    have hsz : BLOCK_NODE_GAS_LIMIT + 8 ≤ blockNodeSize a.preset := by
                      unfold BLOCK_NODE_GAS_LIMIT; cases a.preset <;> decide
                    have hmul : (nodeParent a.preset m a cur + 1) * blockNodeSize a.preset ≤
                        blocksCount m a * blockNodeSize a.preset := Nat.mul_le_mul_right _ (by omega)
                    rw [Nat.succ_mul] at hmul; omega) hj
                simpa [blockNodeAddr, addr_add_always, Nat.add_assoc] using hw
          · simp only [hpp, ↓reduceIte] at htail
            exact ih _ hpar_cnt acc htail q hq

private theorem dataBytes_false_of_all (e : Env) (evs : List Event)
    (hall : ∀ acc ∈ evs.flatMap Event.accesses, acc.write = false) :
    dataBytes e false evs =
      ((evs.flatMap Event.accesses).flatMap DataAccess.addresses).filter
        (fun p => !decide (stack e p) && !decide (image e p)) := by
  dsimp only [dataBytes]
  have hf : (evs.flatMap Event.accesses).filter (fun acc => acc.write == false) =
      evs.flatMap Event.accesses := by
    rw [List.filter_eq_self]
    intro acc hacc
    simp [hall acc hacc]
  rw [hf]

private theorem dataBytes_true_nil_of_all (e : Env) (evs : List Event)
    (hall : ∀ acc ∈ evs.flatMap Event.accesses, acc.write = false) :
    dataBytes e true evs = [] := by
  dsimp only [dataBytes]
  have hf : (evs.flatMap Event.accesses).filter (fun acc => acc.write == true) = [] := by
    rw [List.filter_eq_nil_iff]
    intro acc hacc
    simp [hall acc hacc]
  rw [hf]; rfl

private theorem calls_eq_nil_of_all (e : Env) (evs : List Event)
    (hall : ∀ ev ∈ evs, ev.target = none) :
    calls e evs = [] := by
  dsimp only [calls]
  induction evs with
  | nil => rfl
  | cons ev tl ih =>
    simp only [List.filterMap_cons]
    have hnone := hall ev List.mem_cons_self
    rw [hnone]; dsimp only [Option.map]
    exact ih fun e' he => hall e' (List.mem_cons_of_mem _ he)

private theorem stackUse_eq_zero_of_sp (e : Env) (evs : List Event)
    (hall : ∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5) :
    stackUse e evs = 0 := by
  dsimp only [stackUse]
  have hzero : ∀ (l : List Event) (acc : Nat),
      (∀ ev ∈ l, ev.sp = e.cpu.reg 2#5) → acc = 0 →
      (l.map fun ev => (e.cpu.reg 2#5 - ev.sp).toNat).foldl max acc = 0 := by
    intro l
    induction l with
    | nil => intro acc _ hacc; exact hacc
    | cons ev tl ih =>
      intro acc hl hacc
      simp only [List.map_cons, List.foldl_cons]
      apply ih _ (fun e' he => hl e' (List.mem_cons_of_mem _ he))
      rw [hl ev List.mem_cons_self, BitVec.sub_self, hacc]
      rfl
  exact hzero evs 0 hall rfl

/-! ## Loop and Function Evaluation -/

private theorem eval_loop (e : Env) (refMem : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry refMem a) (hvar : VariantMatch e a.preset)
    (hadm : Admissible (argsList a) (spec.stackBound .riscv64 refMem a)
      (spec.readable refMem a) (spec.writable refMem a) e refMem) :
    ∀ cur, cur < blocksCount refMem a →
      ∀ (m : SailMachine) (s : CPU) (bid : Nat),
        bid < 2 ^ 64 →
        StateAgrees e.canRead m s →
        ScalarBoard m →
        s.mem = refMem →
        s.pc = e.base + 0x16#64 →
        s.reg 10#5 = addr a.store →
        s.reg 12#5 = addr (blockNodeAddr a.preset refMem a cur) →
        s.reg 13#5 = BitVec.ofNat 64 bid →
        s.reg 2#5 = e.cpu.reg 2#5 →
        s.reg 1#5 = e.cpu.reg 1#5 →
        (∀ r ∈ lp64dPreservedRegs, s.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) →
        ∃ mf sf evs,
          SailWalk e.canRead m s mf sf evs ∧
          (sf.reg 10#5).toNat =
            (match walkGasLimit refMem a bid (cur + 1) cur with
             | .ok _ => Status.OK
             | .error code => code) ∧
          (∀ limit, walkGasLimit refMem a bid (cur + 1) cur = .ok limit →
            sf.reg 11#5 = BitVec.ofNat 64 limit) ∧
          sf.mem = refMem ∧
          sf.pc = e.cpu.reg 1#5 ∧
          (∀ r ∈ lp64dPreservedRegs, sf.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
          evs.flatMap Event.accesses = loopAccesses refMem a (cur + 1) cur ∧
          evs.length = loopSteps refMem a (cur + 1) cur ∧
          (∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5 ∧ ev.target = none) := by
  intro cur
  induction cur using Nat.strongRecOn with
  | ind cur ih =>
    intro hcur m s bid hbid_lt hag hbd hmem hpc hx10 hx12 hx13 hx2 hx1 hpres
    obtain ⟨v, _, hv_eq, htb, _, _, _, hplaced, himgRead_eq, hrw, _⟩ := hvar
    obtain ⟨hwin, hba, himg_v, hpad⟩ := hplaced ▸ hadm.placed
    have himgRead : ∀ q, Within e.base.toNat 98 q → e.canRead q 1 = true := himgRead_eq ▸ hadm.imageRead
    have himg : ∀ i < 98, e.cpu.mem (e.base + BitVec.ofNat 64 i) = linkedByte a.preset i := by
      intro i hi; rw [← hv_eq]; exact himg_v i hi
    have himg_s : ∀ i < 98, s.mem (e.base + BitVec.ofNat 64 i) = linkedByte a.preset i := by
      intro i hi; rw [hmem, ← hadm.memory]; exact himg i hi
    have hread : ∀ q, spec.readable refMem a q → e.canRead q 1 = true := hadm.readPerm
    have hent0 := hent
    rcases hent with ⟨hstore_al, hstore_fit, hbo_al, hbo_ge, hfit_base, _, hpar_rel⟩
    have hra2 : (s.reg 1#5).toNat % 2 = 0 := by rw [hx1]; exact hadm.raEven
    have hbo_lt : blocksPartOffset refMem a < 2 ^ 64 := blocksPartOffset_lt refMem a
    have hpar_node_lt : nodeParent a.preset refMem a cur < 2 ^ 64 := nodeParent_lt a.preset refMem a cur
    have hpp_lt : nodeParentPayload a.preset refMem a cur < 2 ^ 64 := nodeParentPayload_lt a.preset refMem a cur
    have hse10 : ((10#5 +++ 0b000#3 : BitVec 8) |> fun x => zero_extend (m := 12) x) = 0x50#12 := by decide
    have hse50 : (0x50#12 : BitVec 12).signExtend 64 = BitVec.ofNat 64 (0x50#12 : BitVec 12).toNat := by decide
    have htoNat50 : (0x50#12 : BitVec 12).toNat = BLOCK_NODE_PARENT := by decide
    have hpar_sz : BLOCK_NODE_PARENT + 8 ≤ blockNodeSize a.preset := by
      unfold BLOCK_NODE_PARENT; cases a.preset <;> decide
    have hpar_fit := fits_node_field hfit_base hcur hpar_sz
    have hpar_al : (blockNodeAddr a.preset refMem a cur + BLOCK_NODE_PARENT) % 8 = 0 := by
      have hm := blockNodeAddr_mod8 (p := a.preset) (m := refMem) (a := a) hstore_al hbo_al cur
      unfold BLOCK_NODE_PARENT; omega
    have hpar_addr : s.reg 12#5 + BitVec.ofNat 64 (0x50#12 : BitVec 12).toNat =
        addr (blockNodeAddr a.preset refMem a cur + BLOCK_NODE_PARENT) := by
      rw [hx12, htoNat50, addr_add_always]
    have hpar_perm := canRead_node_field hread hfit_base hcur hpar_sz
    obtain ⟨m1, hm1, hbd1, hag1⟩ := step_cld_imm a.preset m s e.base 0x16 (by decide) (by decide) (by decide)
      0x6a38#16 (lh_16 a.preset) (by decide) 10#5 0x50#12 (by decide) hse50 4#3 6#3 12#5 14#5
      rfl rfl i16 rfl (dec_16 m hbd) _ hpar_fit hpar_al hpar_addr hag hbd hwin hba himg_s himgRead hpad hrw hpc hpar_perm
    obtain ⟨s1, hs1_step⟩ : ∃ s1, s1 = cpuStep s i16 := ⟨_, rfl⟩
    have hs1_eq : s1 = cpuPut (cpuAdvance s 2) 14#5 (read64Mem s.mem (s.reg 12#5 + 0x50#64)) := hs1_step.trans (cpuStep_16 s)
    have hag1 : StateAgrees e.canRead m1 s1 := by rw [hs1_eq]; exact hag1
    have hs1_mem : s1.mem = refMem := by rw [hs1_eq]; exact hmem
    have hs1_pc : s1.pc = e.base + 0x18#64 := by
      rw [hs1_eq, cpuPut, cpuAdvance, hpc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs1_x10 : s1.reg 10#5 = addr a.store := by
      rw [hs1_eq, cpuPut_reg_ne _ (by decide) (by decide)]; exact hx10
    have hs1_x12 : s1.reg 12#5 = addr (blockNodeAddr a.preset refMem a cur) := by
      rw [hs1_eq, cpuPut_reg_ne _ (by decide) (by decide)]; exact hx12
    have hs1_x13 : s1.reg 13#5 = BitVec.ofNat 64 bid := by
      rw [hs1_eq, cpuPut_reg_ne _ (by decide) (by decide)]; exact hx13
    have hs1_x14 : s1.reg 14#5 = BitVec.ofNat 64 (nodeParent a.preset refMem a cur) := by
      rw [hs1_eq, cpuPut_reg_eq _ (by decide)]
      have h50 : (0x50#64 : BitVec 64) = BitVec.ofNat 64 (0x50#12 : BitVec 12).toNat := by decide
      rw [h50, hpar_addr, hmem, addr]
      exact read64Mem_eq_ofNat_u64At refMem (blockNodeAddr a.preset refMem a cur + BLOCK_NODE_PARENT) hpar_fit
    have hs1_sp : s1.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs1_eq, cpuPut_reg_ne _ (by decide) (by decide)]; exact hx2
    have hs1_ra : s1.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs1_eq, cpuPut_reg_ne _ (by decide) (by decide)]; exact hx1
    have hs1_pres : ∀ r ∈ lp64dPreservedRegs, s1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr
      rw [hs1_eq, cpuPut_reg_ne _ (lp64dPreserved_ne_0 hr) (lp64dPreserved_ne_14 hr)]
      exact hpres r hr
    have himg_s1 : ∀ i < 98, s1.mem (e.base + BitVec.ofNat 64 i) = linkedByte a.preset i := by
      intro i hi; rw [hs1_mem, ← hadm.memory]; exact himg i hi
    obtain ⟨m2, hm2, hbd2, hag2⟩ := step_cli_reg a.preset m1 s1 e.base 0x18 (by decide) (by decide) (by decide)
      0x57fd#16 (lh_18 a.preset) (by decide) 0x3f#6 15#5 i18 rfl (dec_18 m1 hbd1) hag1 hbd1 hwin hba himg_s1 himgRead hpad hs1_pc
    obtain ⟨s2, hs2_step⟩ : ∃ s2, s2 = cpuStep s1 i18 := ⟨_, rfl⟩
    have hs2_eq : s2 = cpuPut (cpuAdvance s1 2) 15#5 0xffffffffffffffff#64 := hs2_step.trans (cpuStep_18 s1)
    have hag2 : StateAgrees e.canRead m2 s2 := by rw [hs2_eq]; exact hag2
    have hs2_mem : s2.mem = refMem := by rw [hs2_eq]; exact hs1_mem
    have hs2_pc : s2.pc = e.base + 0x1a#64 := by
      rw [hs2_eq, cpuPut, cpuAdvance, hs1_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs2_x10 : s2.reg 10#5 = addr a.store := by
      rw [hs2_eq, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs1_x10
    have hs2_x12 : s2.reg 12#5 = addr (blockNodeAddr a.preset refMem a cur) := by
      rw [hs2_eq, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs1_x12
    have hs2_x13 : s2.reg 13#5 = BitVec.ofNat 64 bid := by
      rw [hs2_eq, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs1_x13
    have hs2_x14 : s2.reg 14#5 = BitVec.ofNat 64 (nodeParent a.preset refMem a cur) := by
      rw [hs2_eq, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs1_x14
    have hs2_x15 : s2.reg 15#5 = 0xffffffffffffffff#64 := by
      rw [hs2_eq, cpuPut_reg_eq _ (by decide)]
    have hs2_sp : s2.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs2_eq, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs1_sp
    have hs2_ra : s2.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs2_eq, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs1_ra
    have hs2_pres : ∀ r ∈ lp64dPreservedRegs, s2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr
      rw [hs2_eq, cpuPut_reg_ne _ (lp64dPreserved_ne_0 hr) (lp64dPreserved_ne_15 hr)]
      exact hs1_pres r hr
    have himg_s2 : ∀ i < 98, s2.mem (e.base + BitVec.ofNat 64 i) = linkedByte a.preset i := by
      intro i hi; rw [hs2_mem, ← hadm.memory]; exact himg i hi
    obtain ⟨m3, hm3, hbd3, hag3⟩ := step_1a a.preset m2 s2 e.base hag2 hbd2 hwin hba himg_s2 himgRead hpad hs2_pc
    obtain ⟨s3, hs3_step⟩ : ∃ s3, s3 = cpuStep s2 i1a := ⟨_, rfl⟩
    have hs3_eq : s3 = if s2.reg 14#5 = s2.reg 15#5 then { s2 with pc := s2.pc + 0x38#64 } else cpuAdvance s2 4 := hs3_step.trans (cpuStep_1a s2)
    have hnone_iff : s2.reg 14#5 = s2.reg 15#5 ↔ nodeParent a.preset refMem a cur = NODE_NONE := by
      rw [hs2_x14, hs2_x15]
      have hne : (0xffffffffffffffff#64 : BitVec 64) = BitVec.ofNat 64 NODE_NONE := by decide
      rw [hne]
      constructor
      · intro h
        have h' := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpar_node_lt,
          Nat.mod_eq_of_lt (by unfold NODE_NONE; decide)] at h'
        exact h'
      · intro h; rw [h]
    by_cases hpar_none : nodeParent a.preset refMem a cur = NODE_NONE
    · have hcond : s2.reg 14#5 = s2.reg 15#5 := hnone_iff.mpr hpar_none
      have hag3 : StateAgrees e.canRead m3 s3 := hs3_step ▸ hag3
      have hs3_mem : s3.mem = refMem := by rw [hs3_eq, cpu_pc_branch_mem, hs2_mem]
      have hs3_pc : s3.pc = e.base + 0x52#64 := by
        simp only [hs3_eq, eq_true hcond, ite_true]; rw [hs2_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
      have hs3_x13 : s3.reg 13#5 = BitVec.ofNat 64 bid := by
        rw [hs3_eq, cpu_pc_branch_reg]; exact hs2_x13
      have hs3_sp : s3.reg 2#5 = e.cpu.reg 2#5 := by
        rw [hs3_eq, cpu_pc_branch_reg]; exact hs2_sp
      have hs3_ra : s3.reg 1#5 = e.cpu.reg 1#5 := by
        rw [hs3_eq, cpu_pc_branch_reg]; exact hs2_ra
      have hs3_pres : ∀ r ∈ lp64dPreservedRegs, s3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
        intro r hr; rw [hs3_eq, cpu_pc_branch_reg]; exact hs2_pres r hr
      have himg_s3 : ∀ i < 98, s3.mem (e.base + BitVec.ofNat 64 i) = linkedByte a.preset i := by
        intro i hi; rw [hs3_mem, ← hadm.memory]; exact himg i hi
      obtain ⟨m4, hm4, hbd4, hag4⟩ := step_cmv_reg a.preset m3 s3 e.base 0x52 (by decide) (by decide) (by decide)
        0x85b6#16 (lh_52 a.preset) (by decide) 11#5 13#5 i52 rfl (dec_52 m3 hbd3) hag3 hbd3 hwin hba himg_s3 himgRead hpad hs3_pc
      obtain ⟨s4, hs4_step⟩ : ∃ s4, s4 = cpuStep s3 i52 := ⟨_, rfl⟩
      have hs4_eq : s4 = cpuPut (cpuAdvance s3 2) 11#5 (s3.reg 13#5) := hs4_step.trans (cpuStep_52 s3)
      have hag4 : StateAgrees e.canRead m4 s4 := by rw [hs4_eq]; exact hag4
      have hs4_mem : s4.mem = refMem := by rw [hs4_eq]; exact hs3_mem
      have hs4_pc : s4.pc = e.base + 0x54#64 := by
        rw [hs4_eq, cpuPut, cpuAdvance, hs3_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
      have hs4_x11 : s4.reg 11#5 = BitVec.ofNat 64 bid := by
        rw [hs4_eq, cpuPut_reg_eq _ (by decide)]; exact hs3_x13
      have hs4_sp : s4.reg 2#5 = e.cpu.reg 2#5 := by
        rw [hs4_eq, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs3_sp
      have hs4_ra : s4.reg 1#5 = e.cpu.reg 1#5 := by
        rw [hs4_eq, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs3_ra
      have hs4_pres : ∀ r ∈ lp64dPreservedRegs, s4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
        intro r hr; rw [hs4_eq, cpuPut_reg_ne _ (lp64dPreserved_ne_0 hr) (lp64dPreserved_ne_11 hr)]; exact hs3_pres r hr
      have himg_s4 : ∀ i < 98, s4.mem (e.base + BitVec.ofNat 64 i) = linkedByte a.preset i := by
        intro i hi; rw [hs4_mem, ← hadm.memory]; exact himg i hi
      obtain ⟨m5, hm5, hbd5, hag5⟩ := step_cli_reg a.preset m4 s4 e.base 0x54 (by decide) (by decide) (by decide)
        0x4501#16 (lh_54 a.preset) (by decide) 0#6 10#5 i54 rfl (dec_54 m4 hbd4) hag4 hbd4 hwin hba himg_s4 himgRead hpad hs4_pc
      obtain ⟨s5, hs5_step⟩ : ∃ s5, s5 = cpuStep s4 i54 := ⟨_, rfl⟩
      have hs5_eq : s5 = cpuPut (cpuAdvance s4 2) 10#5 0#64 := hs5_step.trans (cpuStep_54 s4)
      have hag5 : StateAgrees e.canRead m5 s5 := by rw [hs5_eq]; exact hag5
      have hs5_mem : s5.mem = refMem := by rw [hs5_eq]; exact hs4_mem
      have hs5_pc : s5.pc = e.base + 0x56#64 := by
        rw [hs5_eq, cpuPut, cpuAdvance, hs4_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
      have hs5_x10 : s5.reg 10#5 = 0#64 := by rw [hs5_eq, cpuPut_reg_eq _ (by decide)]
      have hs5_x11 : s5.reg 11#5 = BitVec.ofNat 64 bid := by
        rw [hs5_eq, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs4_x11
      have hs5_sp : s5.reg 2#5 = e.cpu.reg 2#5 := by
        rw [hs5_eq, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs4_sp
      have hs5_ra : s5.reg 1#5 = e.cpu.reg 1#5 := by
        rw [hs5_eq, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs4_ra
      have hs5_pres : ∀ r ∈ lp64dPreservedRegs, s5.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
        intro r hr; rw [hs5_eq, cpuPut_reg_ne _ (lp64dPreserved_ne_0 hr) (lp64dPreserved_ne_10 hr)]; exact hs4_pres r hr
      have himg_s5 : ∀ i < 98, s5.mem (e.base + BitVec.ofNat 64 i) = linkedByte a.preset i := by
        intro i hi; rw [hs5_mem, ← hadm.memory]; exact himg i hi
      obtain ⟨mf, hmf, _, hagf⟩ := step_ret_at a.preset m5 s5 e.base 0x56 (by decide) (by decide) (by decide)
        (lh_56 a.preset) hag5 hbd5 hwin hba himg_s5 himgRead hpad hs5_pc (hs5_ra ▸ hadm.raEven)
      obtain ⟨sf, hsf_step⟩ : ∃ sf, sf = cpuStep s5 iRet := ⟨_, rfl⟩
      have hsf_eq : sf = { s5 with pc := s5.reg 1#5 } := hsf_step.trans (cpuStep_ret s5)
      have hagf : StateAgrees e.canRead mf sf := hsf_step ▸ hagf
      let evs : List Event :=
        [{ pc := s.pc, sp := s.reg 2#5, accesses := dataAccessesAt s i16, target := none },
         { pc := s1.pc, sp := s1.reg 2#5, accesses := dataAccessesAt s1 i18, target := none },
         { pc := s2.pc, sp := s2.reg 2#5, accesses := dataAccessesAt s2 i1a, target := none },
         { pc := s3.pc, sp := s3.reg 2#5, accesses := dataAccessesAt s3 i52, target := none },
         { pc := s4.pc, sp := s4.reg 2#5, accesses := dataAccessesAt s4 i54, target := none },
         { pc := s5.pc, sp := s5.reg 2#5, accesses := dataAccessesAt s5 iRet, target := none }]
      refine ⟨mf, sf, evs,
        .step rfl hm1 hs1_step hag1 (.step rfl hm2 hs2_step hag2 (.step rfl hm3 hs3_step hag3
          (.step rfl hm4 hs4_step hag4 (.step rfl hm5 hs5_step hag5 (.last rfl hmf hsf_step hagf))))),
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hsf_eq, cpu_with_pc_reg, hs5_x10]
        simp [walkGasLimit, hpar_none, Status.OK]
      · intro limit hlim
        simp [walkGasLimit, hpar_none] at hlim
        subst hlim
        rw [hsf_eq, cpu_with_pc_reg, hs5_x11]
      · rw [hsf_eq]; exact hs5_mem
      · rw [hsf_eq]; exact hs5_ra
      · intro r hr; rw [hsf_eq, cpu_with_pc_reg]; exact hs5_pres r hr
      · simp only [evs, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          dataAccessesAt, hx12]
        rw [show (0x50#64 : BitVec 64) = BitVec.ofNat 64 (0x50#12 : BitVec 12).toNat from by decide,
          show addr (blockNodeAddr a.preset refMem a cur) + BitVec.ofNat 64 (0x50#12 : BitVec 12).toNat =
            addr (blockNodeAddr a.preset refMem a cur + BLOCK_NODE_PARENT) from by
            rw [htoNat50, addr_add_always]]
        simp [loopAccesses, hpar_none]
      · simp [evs, loopSteps, hpar_none]
      · intro ev hev
        simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨hx2, rfl⟩
        · exact ⟨hs1_sp, rfl⟩
        · exact ⟨hs2_sp, rfl⟩
        · exact ⟨hs3_sp, rfl⟩
        · exact ⟨hs4_sp, rfl⟩
        · exact ⟨hs5_sp, rfl⟩
    · have hcond : s2.reg 14#5 ≠ s2.reg 15#5 := mt hnone_iff.mp hpar_none
      have hag3 : StateAgrees e.canRead m3 s3 := hs3_step ▸ hag3
      have hs3_mem : s3.mem = refMem := by rw [hs3_eq, cpu_pc_branch_mem, hs2_mem]
      have hs3_pc : s3.pc = e.base + 0x1e#64 := by
        simp only [hs3_eq, eq_false hcond, ite_false]; rw [cpuAdvance, hs2_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
      have hs3_x10 : s3.reg 10#5 = addr a.store := by rw [hs3_eq, cpu_pc_branch_reg]; exact hs2_x10
      have hs3_x12 : s3.reg 12#5 = addr (blockNodeAddr a.preset refMem a cur) := by
        rw [hs3_eq, cpu_pc_branch_reg]; exact hs2_x12
      have hs3_x13 : s3.reg 13#5 = BitVec.ofNat 64 bid := by rw [hs3_eq, cpu_pc_branch_reg]; exact hs2_x13
      have hs3_x14 : s3.reg 14#5 = BitVec.ofNat 64 (nodeParent a.preset refMem a cur) := by
        rw [hs3_eq, cpu_pc_branch_reg]; exact hs2_x14
      have hs3_sp : s3.reg 2#5 = e.cpu.reg 2#5 := by rw [hs3_eq, cpu_pc_branch_reg]; exact hs2_sp
      have hs3_ra : s3.reg 1#5 = e.cpu.reg 1#5 := by rw [hs3_eq, cpu_pc_branch_reg]; exact hs2_ra
      have hs3_pres : ∀ r ∈ lp64dPreservedRegs, s3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
        intro r hr; rw [hs3_eq, cpu_pc_branch_reg]; exact hs2_pres r hr
      have himg_s3 : ∀ i < 98, s3.mem (e.base + BitVec.ofNat 64 i) = linkedByte a.preset i := by
        intro i hi; rw [hs3_mem, ← hadm.memory]; exact himg i hi
      -- 0x1e: ld x15, 0x100(x12)
      have hpp_sz : BLOCK_NODE_PARENT_PAYLOAD + 8 ≤ blockNodeSize a.preset := by
        unfold BLOCK_NODE_PARENT_PAYLOAD; cases a.preset <;> decide
      have hpp_fit := fits_node_field hfit_base hcur hpp_sz
      have hpp_al : (blockNodeAddr a.preset refMem a cur + BLOCK_NODE_PARENT_PAYLOAD) % 8 = 0 := by
        have hm := blockNodeAddr_mod8 (p := a.preset) (m := refMem) (a := a) hstore_al hbo_al cur
        unfold BLOCK_NODE_PARENT_PAYLOAD; omega
      have hpp_addr : s3.reg 12#5 + BitVec.ofNat 64 (0x100#12 : BitVec 12).toNat =
          addr (blockNodeAddr a.preset refMem a cur + BLOCK_NODE_PARENT_PAYLOAD) := by
        rw [hs3_x12, show (0x100#12 : BitVec 12).toNat = BLOCK_NODE_PARENT_PAYLOAD from by decide, addr_add_always]
      have hpp_perm := canRead_node_field hread hfit_base hcur hpp_sz
      obtain ⟨m4, hm4, hbd4, hag4⟩ := step_load8_imm a.preset m3 s3 e.base 0x1e (by decide) (by decide)
        0x10063783#32 (lw_1e a.preset) (not_rvc_1e a.preset) 0x100#12 12#5 15#5 i1e rfl (dec_1e m3 hbd3)
        (by decide) _ hpp_fit hpp_al hpp_addr hag3 hbd3 hwin hba himg_s3 himgRead hpad hrw hs3_pc hpp_perm
      obtain ⟨s4, hs4_step⟩ : ∃ s4, s4 = cpuStep s3 i1e := ⟨_, rfl⟩
      have hs4_eq : s4 = cpuPut (cpuAdvance s3 4) 15#5 (read64Mem s3.mem (s3.reg 12#5 + 0x100#64)) := hs4_step.trans (cpuStep_1e s3)
      have hag4 : StateAgrees e.canRead m4 s4 := by rw [hs4_eq]; exact hag4
      have hs4_mem : s4.mem = refMem := by rw [hs4_eq]; exact hs3_mem
      have hs4_pc : s4.pc = e.base + 0x22#64 := by
        rw [hs4_eq, cpuPut, cpuAdvance, hs3_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
      have hs4_x10 : s4.reg 10#5 = addr a.store := by
        rw [hs4_eq, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs3_x10
      have hs4_x13 : s4.reg 13#5 = BitVec.ofNat 64 bid := by
        rw [hs4_eq, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs3_x13
      have hs4_x14 : s4.reg 14#5 = BitVec.ofNat 64 (nodeParent a.preset refMem a cur) := by
        rw [hs4_eq, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs3_x14
      have hs4_x15 : s4.reg 15#5 = BitVec.ofNat 64 (nodeParentPayload a.preset refMem a cur) := by
        rw [hs4_eq, cpuPut_reg_eq _ (by decide)]
        have h100 : (0x100#64 : BitVec 64) = BitVec.ofNat 64 (0x100#12 : BitVec 12).toNat := by decide
        rw [h100, hpp_addr, hs3_mem, addr]
        exact read64Mem_eq_ofNat_u64At refMem (blockNodeAddr a.preset refMem a cur + BLOCK_NODE_PARENT_PAYLOAD) hpp_fit
      have hs4_sp : s4.reg 2#5 = e.cpu.reg 2#5 := by
        rw [hs4_eq, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs3_sp
      have hs4_ra : s4.reg 1#5 = e.cpu.reg 1#5 := by
        rw [hs4_eq, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs3_ra
      have hs4_pres : ∀ r ∈ lp64dPreservedRegs, s4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
        intro r hr; rw [hs4_eq, cpuPut_reg_ne _ (lp64dPreserved_ne_0 hr) (lp64dPreserved_ne_15 hr)]; exact hs3_pres r hr
      have himg_s4 : ∀ i < 98, s4.mem (e.base + BitVec.ofNat 64 i) = linkedByte a.preset i := by
        intro i hi; rw [hs4_mem, ← hadm.memory]; exact himg i hi
      -- 0x22: ld x16, 0x108(x10)
      have hbo_fit := fits_bo hstore_fit
      have hbo_al2 : (a.store + STORE_BLOCKS_OFFSET) % 8 = 0 := by unfold STORE_BLOCKS_OFFSET; omega
      have hbo_addr : s4.reg 10#5 + BitVec.ofNat 64 (0x108#12 : BitVec 12).toNat =
          addr (a.store + STORE_BLOCKS_OFFSET) := by
        rw [hs4_x10, show (0x108#12 : BitVec 12).toNat = STORE_BLOCKS_OFFSET from by decide, addr_add_always]
      have hbo_perm := canRead_store_field hread hstore_fit (off := STORE_BLOCKS_OFFSET)
        (by unfold STORE_BLOCKS_OFFSET STORE_FIXED CONFIG_SIZE; decide)
      obtain ⟨m5, hm5, hbd5, hag5⟩ := step_load8_imm a.preset m4 s4 e.base 0x22 (by decide) (by decide)
        0x10853803#32 (lw_22 a.preset) (not_rvc_22 a.preset) 0x108#12 10#5 16#5 i00 rfl (dec_00 m4 hbd4)
        (by decide) _ hbo_fit hbo_al2 hbo_addr hag4 hbd4 hwin hba himg_s4 himgRead hpad hrw hs4_pc hbo_perm
      obtain ⟨s5, hs5_step⟩ : ∃ s5, s5 = cpuStep s4 i00 := ⟨_, rfl⟩
      have hs5_eq : s5 = cpuPut (cpuAdvance s4 4) 16#5 (read64Mem s4.mem (s4.reg 10#5 + 0x108#64)) := hs5_step.trans (cpuStep_00 s4)
      have hag5 : StateAgrees e.canRead m5 s5 := by rw [hs5_eq]; exact hag5
      have hs5_mem : s5.mem = refMem := by rw [hs5_eq]; exact hs4_mem
      have hs5_pc : s5.pc = e.base + 0x26#64 := by
        rw [hs5_eq, cpuPut, cpuAdvance, hs4_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
      have hs5_x10 : s5.reg 10#5 = addr a.store := by
        rw [hs5_eq, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs4_x10
      have hs5_x13 : s5.reg 13#5 = BitVec.ofNat 64 bid := by
        rw [hs5_eq, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs4_x13
      have hs5_x14 : s5.reg 14#5 = BitVec.ofNat 64 (nodeParent a.preset refMem a cur) := by
        rw [hs5_eq, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs4_x14
      have hs5_x15 : s5.reg 15#5 = BitVec.ofNat 64 (nodeParentPayload a.preset refMem a cur) := by
        rw [hs5_eq, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs4_x15
      have hs5_x16 : s5.reg 16#5 = BitVec.ofNat 64 (blocksPartOffset refMem a) := by
        rw [hs5_eq, cpuPut_reg_eq _ (by decide)]
        have h108 : (0x108#64 : BitVec 64) = BitVec.ofNat 64 (0x108#12 : BitVec 12).toNat := by decide
        rw [h108, hbo_addr, hs4_mem, addr]
        exact read64Mem_eq_ofNat_u64At refMem (a.store + STORE_BLOCKS_OFFSET) hbo_fit
      have hs5_sp : s5.reg 2#5 = e.cpu.reg 2#5 := by
        rw [hs5_eq, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs4_sp
      have hs5_ra : s5.reg 1#5 = e.cpu.reg 1#5 := by
        rw [hs5_eq, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs4_ra
      have hs5_pres : ∀ r ∈ lp64dPreservedRegs, s5.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
        intro r hr; rw [hs5_eq, cpuPut_reg_ne _ (lp64dPreserved_ne_0 hr) (lp64dPreserved_ne_16 hr)]; exact hs4_pres r hr
      have himg_s5 : ∀ i < 98, s5.mem (e.base + BitVec.ofNat 64 i) = linkedByte a.preset i := by
        intro i hi; rw [hs5_mem, ← hadm.memory]; exact himg i hi
      -- 0x26: c.add x16, x10
      obtain ⟨m6, hm6, hbd6, hag6⟩ := step_cadd_reg a.preset m5 s5 e.base 0x26 (by decide) (by decide) (by decide)
        0x982a#16 (lh_26 a.preset) (by decide) 16#5 10#5 i04 rfl (dec_04 m5 hbd5) hag5 hbd5 hwin hba himg_s5 himgRead hpad hs5_pc
      obtain ⟨s6, hs6_step⟩ : ∃ s6, s6 = cpuStep s5 i04 := ⟨_, rfl⟩
      have hs6_eq : s6 = cpuPut (cpuAdvance s5 2) 16#5 (s5.reg 16#5 + s5.reg 10#5) := hs6_step.trans (cpuStep_04 s5)
      have hag6 : StateAgrees e.canRead m6 s6 := by rw [hs6_eq]; exact hag6
      have hs6_mem : s6.mem = refMem := by rw [hs6_eq]; exact hs5_mem
      have hs6_pc : s6.pc = e.base + 0x28#64 := by
        rw [hs6_eq, cpuPut, cpuAdvance, hs5_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
      have hs6_x10 : s6.reg 10#5 = addr a.store := by
        rw [hs6_eq, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs5_x10
      have hs6_x13 : s6.reg 13#5 = BitVec.ofNat 64 bid := by
        rw [hs6_eq, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs5_x13
      have hs6_x14 : s6.reg 14#5 = BitVec.ofNat 64 (nodeParent a.preset refMem a cur) := by
        rw [hs6_eq, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs5_x14
      have hs6_x15 : s6.reg 15#5 = BitVec.ofNat 64 (nodeParentPayload a.preset refMem a cur) := by
        rw [hs6_eq, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs5_x15
      have hs6_x16 : s6.reg 16#5 = addr (blocksBase refMem a) := by
        rw [hs6_eq, cpuPut_reg_eq _ (by decide), hs5_x16, hs5_x10, addr, ← BitVec.ofNat_add, Nat.add_comm]; rfl
      have hs6_sp : s6.reg 2#5 = e.cpu.reg 2#5 := by
        rw [hs6_eq, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs5_sp
      have hs6_ra : s6.reg 1#5 = e.cpu.reg 1#5 := by
        rw [hs6_eq, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs5_ra
      have hs6_pres : ∀ r ∈ lp64dPreservedRegs, s6.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
        intro r hr; rw [hs6_eq, cpuPut_reg_ne _ (lp64dPreserved_ne_0 hr) (lp64dPreserved_ne_16 hr)]; exact hs5_pres r hr
      have himg_s6 : ∀ i < 98, s6.mem (e.base + BitVec.ofNat 64 i) = linkedByte a.preset i := by
        intro i hi; rw [hs6_mem, ← hadm.memory]; exact himg i hi
      -- 0x28: li x17, blockNodeSize
      obtain ⟨m7, hm7, hbd7, hag7⟩ := step_li_17 a.preset m6 s6 e.base 0x28 (by decide) (by decide)
        lw_28_main lw_28_min (not_rvc_28 a.preset) hag6 hbd6 hwin hba himg_s6 himgRead hpad hs6_pc
      obtain ⟨s7, hs7_step⟩ : ∃ s7, s7 = cpuStep s6 (i06 a.preset) := ⟨_, rfl⟩
      have hs7_eq : s7 = cpuPut (cpuAdvance s6 4) 17#5 ((BitVec.ofNat 12 (blockNodeSize a.preset)).signExtend 64) := hs7_step.trans (cpuStep_06 s6 a.preset)
      have hag7 : StateAgrees e.canRead m7 s7 := by rw [hs7_eq]; exact hag7
      have hs7_mem : s7.mem = refMem := by rw [hs7_eq]; exact hs6_mem
      have hs7_pc : s7.pc = e.base + 0x2c#64 := by
        rw [hs7_eq, cpuPut, cpuAdvance, hs6_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
      have hs7_x10 : s7.reg 10#5 = addr a.store := by
        rw [hs7_eq, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs6_x10
      have hs7_x13 : s7.reg 13#5 = BitVec.ofNat 64 bid := by
        rw [hs7_eq, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs6_x13
      have hs7_x14 : s7.reg 14#5 = BitVec.ofNat 64 (nodeParent a.preset refMem a cur) := by
        rw [hs7_eq, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs6_x14
      have hs7_x15 : s7.reg 15#5 = BitVec.ofNat 64 (nodeParentPayload a.preset refMem a cur) := by
        rw [hs7_eq, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs6_x15
      have hs7_x16 : s7.reg 16#5 = addr (blocksBase refMem a) := by
        rw [hs7_eq, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs6_x16
      have hs7_x17 : s7.reg 17#5 = BitVec.ofNat 64 (blockNodeSize a.preset) := by
        rw [hs7_eq, cpuPut_reg_eq _ (by decide)]
        cases a.preset <;> decide
      have hs7_sp : s7.reg 2#5 = e.cpu.reg 2#5 := by
        rw [hs7_eq, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs6_sp
      have hs7_ra : s7.reg 1#5 = e.cpu.reg 1#5 := by
        rw [hs7_eq, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs6_ra
      have hs7_pres : ∀ r ∈ lp64dPreservedRegs, s7.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
        intro r hr; rw [hs7_eq, cpuPut_reg_ne _ (lp64dPreserved_ne_0 hr) (lp64dPreserved_ne_17 hr)]; exact hs6_pres r hr
      have himg_s7 : ∀ i < 98, s7.mem (e.base + BitVec.ofNat 64 i) = linkedByte a.preset i := by
        intro i hi; rw [hs7_mem, ← hadm.memory]; exact himg i hi
      -- 0x2c: mul x17, x14, x17
      obtain ⟨m8, hm8, hbd8, hag8⟩ := step_mul_low a.preset m7 s7 e.base 0x2c (by decide) (by decide)
        0x031708b3#32 (lw_2c a.preset) (not_rvc_2c a.preset) 14#5 i2c rfl (dec_2c m7 hbd7) hag7 hbd7 hwin hba himg_s7 himgRead hpad hs7_pc
      obtain ⟨s8, hs8_step⟩ : ∃ s8, s8 = cpuStep s7 i2c := ⟨_, rfl⟩
      have hs8_eq : s8 = cpuPut (cpuAdvance s7 4) 17#5 (BitVec.ofNat 64 (((s7.reg 14#5).toNat * (s7.reg 17#5).toNat) % 2 ^ 64)) := hs8_step.trans (cpuStep_2c s7)
      have hag8 : StateAgrees e.canRead m8 s8 := by rw [hs8_eq]; exact hag8
      have hpar_lt : nodeParent a.preset refMem a cur < cur := hpar_rel cur hcur hpar_none
      have hpar_cnt : nodeParent a.preset refMem a cur < blocksCount refMem a := Nat.lt_trans hpar_lt hcur
      have hnsz_lt : blockNodeSize a.preset < 2 ^ 64 := by cases a.preset <;> decide
      have hmul_lt : nodeParent a.preset refMem a cur * blockNodeSize a.preset < 2 ^ 64 := by
        have hle : nodeParent a.preset refMem a cur * blockNodeSize a.preset ≤
            blocksCount refMem a * blockNodeSize a.preset := Nat.mul_le_mul_right _ (by omega)
        have hbase_pos : 0 < blocksBase refMem a := by
          unfold blocksBase STORE_FIXED CONFIG_SIZE at *; omega
        unfold Fits at hfit_base; omega
      have hs8_mem : s8.mem = refMem := by rw [hs8_eq]; exact hs7_mem
      have hs8_pc : s8.pc = e.base + 0x30#64 := by
        rw [hs8_eq, cpuPut, cpuAdvance, hs7_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
      have hs8_x10 : s8.reg 10#5 = addr a.store := by
        rw [hs8_eq, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs7_x10
      have hs8_x13 : s8.reg 13#5 = BitVec.ofNat 64 bid := by
        rw [hs8_eq, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs7_x13
      have hs8_x15 : s8.reg 15#5 = BitVec.ofNat 64 (nodeParentPayload a.preset refMem a cur) := by
        rw [hs8_eq, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs7_x15
      have hs8_x16 : s8.reg 16#5 = addr (blocksBase refMem a) := by
        rw [hs8_eq, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs7_x16
      have hs8_x17 : s8.reg 17#5 = BitVec.ofNat 64 (nodeParent a.preset refMem a cur * blockNodeSize a.preset) := by
        rw [hs8_eq, cpuPut_reg_eq _ (by decide), hs7_x14, hs7_x17, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hpar_node_lt, Nat.mod_eq_of_lt hnsz_lt, Nat.mod_eq_of_lt hmul_lt]
      have hs8_sp : s8.reg 2#5 = e.cpu.reg 2#5 := by
        rw [hs8_eq, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs7_sp
      have hs8_ra : s8.reg 1#5 = e.cpu.reg 1#5 := by
        rw [hs8_eq, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs7_ra
      have hs8_pres : ∀ r ∈ lp64dPreservedRegs, s8.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
        intro r hr; rw [hs8_eq, cpuPut_reg_ne _ (lp64dPreserved_ne_0 hr) (lp64dPreserved_ne_17 hr)]; exact hs7_pres r hr
      have himg_s8 : ∀ i < 98, s8.mem (e.base + BitVec.ofNat 64 i) = linkedByte a.preset i := by
        intro i hi; rw [hs8_mem, ← hadm.memory]; exact himg i hi
      -- 0x30: add x12, x16, x17
      obtain ⟨m9, hm9, hbd9, hag9⟩ := step_add_12 a.preset m8 s8 e.base 0x30 (by decide) (by decide)
        (lw_30 a.preset) (not_rvc_30 a.preset) hag8 hbd8 hwin hba himg_s8 himgRead hpad hs8_pc
      obtain ⟨s9, hs9_step⟩ : ∃ s9, s9 = cpuStep s8 i0e := ⟨_, rfl⟩
      have hs9_eq : s9 = cpuPut (cpuAdvance s8 4) 12#5 (s8.reg 16#5 + s8.reg 17#5) := hs9_step.trans (cpuStep_0e s8)
      have hag9 : StateAgrees e.canRead m9 s9 := by rw [hs9_eq]; exact hag9
      have hs9_mem : s9.mem = refMem := by rw [hs9_eq]; exact hs8_mem
      have hs9_pc : s9.pc = e.base + 0x34#64 := by
        rw [hs9_eq, cpuPut, cpuAdvance, hs8_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
      have hs9_x10 : s9.reg 10#5 = addr a.store := by
        rw [hs9_eq, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs8_x10
      have hs9_x12 : s9.reg 12#5 = addr (blockNodeAddr a.preset refMem a (nodeParent a.preset refMem a cur)) := by
        rw [hs9_eq, cpuPut_reg_eq _ (by decide), hs8_x16, hs8_x17, addr, ← BitVec.ofNat_add]; rfl
      have hs9_x13 : s9.reg 13#5 = BitVec.ofNat 64 bid := by
        rw [hs9_eq, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs8_x13
      have hs9_x15 : s9.reg 15#5 = BitVec.ofNat 64 (nodeParentPayload a.preset refMem a cur) := by
        rw [hs9_eq, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs8_x15
      have hs9_sp : s9.reg 2#5 = e.cpu.reg 2#5 := by
        rw [hs9_eq, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs8_sp
      have hs9_ra : s9.reg 1#5 = e.cpu.reg 1#5 := by
        rw [hs9_eq, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs8_ra
      have hs9_pres : ∀ r ∈ lp64dPreservedRegs, s9.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
        intro r hr; rw [hs9_eq, cpuPut_reg_ne _ (lp64dPreserved_ne_0 hr) (lp64dPreserved_ne_12 hr)]; exact hs8_pres r hr
      have himg_s9 : ∀ i < 98, s9.mem (e.base + BitVec.ofNat 64 i) = linkedByte a.preset i := by
        intro i hi; rw [hs9_mem, ← hadm.memory]; exact himg i hi
      -- 0x34: c.addi x15, -1
      obtain ⟨m10, hm10, hbd10, hag10⟩ := step_caddi_m1 a.preset m9 s9 e.base 0x34 (by decide) (by decide) (by decide)
        0x17fd#16 (lh_34 a.preset) (by decide) 15#5 i34 rfl (dec_34 m9 hbd9) hag9 hbd9 hwin hba himg_s9 himgRead hpad hs9_pc
      obtain ⟨s10, hs10_step⟩ : ∃ s10, s10 = cpuStep s9 i34 := ⟨_, rfl⟩
      have hs10_eq : s10 = cpuPut (cpuAdvance s9 2) 15#5 (s9.reg 15#5 + 0xffffffffffffffff#64) := hs10_step.trans (cpuStep_34 s9)
      have hag10 : StateAgrees e.canRead m10 s10 := by rw [hs10_eq]; exact hag10
      have hs10_mem : s10.mem = refMem := by rw [hs10_eq]; exact hs9_mem
      have hs10_pc : s10.pc = e.base + 0x36#64 := by
        rw [hs10_eq, cpuPut, cpuAdvance, hs9_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
      have hs10_x10 : s10.reg 10#5 = addr a.store := by
        rw [hs10_eq, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs9_x10
      have hs10_x12 : s10.reg 12#5 = addr (blockNodeAddr a.preset refMem a (nodeParent a.preset refMem a cur)) := by
        rw [hs10_eq, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs9_x12
      have hs10_x13 : s10.reg 13#5 = BitVec.ofNat 64 bid := by
        rw [hs10_eq, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs9_x13
      have hs10_x15_eq0 : s10.reg 15#5 = 0#64 ↔ nodeParentPayload a.preset refMem a cur = PAYLOAD_STATUS_FULL := by
        rw [hs10_eq, cpuPut_reg_eq _ (by decide), hs9_x15]
        rw [show (0xffffffffffffffff#64 : BitVec 64) = -1#64 from rfl]
        constructor
        · intro h
          have h1 : BitVec.ofNat 64 (nodeParentPayload a.preset refMem a cur) = 1#64 := by
            have := congrArg (· + 1#64) h
            simpa [BitVec.add_assoc] using this
          have h2 := congrArg BitVec.toNat h1
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpp_lt] at h2
          exact h2
        · intro h
          rw [h]; decide
      have hs10_sp : s10.reg 2#5 = e.cpu.reg 2#5 := by
        rw [hs10_eq, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs9_sp
      have hs10_ra : s10.reg 1#5 = e.cpu.reg 1#5 := by
        rw [hs10_eq, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs9_ra
      have hs10_pres : ∀ r ∈ lp64dPreservedRegs, s10.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
        intro r hr; rw [hs10_eq, cpuPut_reg_ne _ (lp64dPreserved_ne_0 hr) (lp64dPreserved_ne_15 hr)]; exact hs9_pres r hr
      have himg_s10 : ∀ i < 98, s10.mem (e.base + BitVec.ofNat 64 i) = linkedByte a.preset i := by
        intro i hi; rw [hs10_mem, ← hadm.memory]; exact himg i hi
      -- 0x36: c.bnez x15, -0x20
      obtain ⟨m11, hm11, hbd11, hag11⟩ := step_36 a.preset m10 s10 e.base hag10 hbd10 hwin hba himg_s10 himgRead hpad hs10_pc
      obtain ⟨s11, hs11_step⟩ : ∃ s11, s11 = cpuStep s10 i36 := ⟨_, rfl⟩
      have hs11_eq : s11 = if s10.reg 15#5 ≠ 0#64 then { s10 with pc := s10.pc + 0xffffffffffffffe0#64 } else cpuAdvance s10 2 := hs11_step.trans (cpuStep_36 s10)
      let evsPre : List Event :=
        [{ pc := s.pc, sp := s.reg 2#5, accesses := dataAccessesAt s i16, target := none },
         { pc := s1.pc, sp := s1.reg 2#5, accesses := dataAccessesAt s1 i18, target := none },
         { pc := s2.pc, sp := s2.reg 2#5, accesses := dataAccessesAt s2 i1a, target := none },
         { pc := s3.pc, sp := s3.reg 2#5, accesses := dataAccessesAt s3 i1e, target := none },
         { pc := s4.pc, sp := s4.reg 2#5, accesses := dataAccessesAt s4 i00, target := none },
         { pc := s5.pc, sp := s5.reg 2#5, accesses := dataAccessesAt s5 i04, target := none },
         { pc := s6.pc, sp := s6.reg 2#5, accesses := dataAccessesAt s6 (i06 a.preset), target := none },
         { pc := s7.pc, sp := s7.reg 2#5, accesses := dataAccessesAt s7 i2c, target := none },
         { pc := s8.pc, sp := s8.reg 2#5, accesses := dataAccessesAt s8 i0e, target := none },
         { pc := s9.pc, sp := s9.reg 2#5, accesses := dataAccessesAt s9 i34, target := none },
         { pc := s10.pc, sp := s10.reg 2#5, accesses := dataAccessesAt s10 i36, target := none }]
      have hevsPre_acc : evsPre.flatMap Event.accesses =
          [⟨false, addr (blockNodeAddr a.preset refMem a cur + BLOCK_NODE_PARENT), 8⟩,
           ⟨false, addr (blockNodeAddr a.preset refMem a cur + BLOCK_NODE_PARENT_PAYLOAD), 8⟩,
           ⟨false, addr (a.store + STORE_BLOCKS_OFFSET), 8⟩] := by
        simp only [evsPre, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          dataAccessesAt, i06, hx12]
        rw [show (0x50#64 : BitVec 64) = BitVec.ofNat 64 (0x50#12 : BitVec 12).toNat from by decide,
          show addr (blockNodeAddr a.preset refMem a cur) + BitVec.ofNat 64 (0x50#12 : BitVec 12).toNat =
            addr (blockNodeAddr a.preset refMem a cur + BLOCK_NODE_PARENT) from by rw [htoNat50, addr_add_always],
          show (0x100#64 : BitVec 64) = BitVec.ofNat 64 (0x100#12 : BitVec 12).toNat from by decide,
          hpp_addr,
          show (0x108#64 : BitVec 64) = BitVec.ofNat 64 (0x108#12 : BitVec 12).toNat from by decide,
          hbo_addr]
        cases a.preset <;> rfl
      have hevsPre_low : ∀ ev ∈ evsPre, ev.sp = e.cpu.reg 2#5 ∧ ev.target = none := by
        intro ev hev
        simp only [evsPre, List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨hx2, rfl⟩
        · exact ⟨hs1_sp, rfl⟩
        · exact ⟨hs2_sp, rfl⟩
        · exact ⟨hs3_sp, rfl⟩
        · exact ⟨hs4_sp, rfl⟩
        · exact ⟨hs5_sp, rfl⟩
        · exact ⟨hs6_sp, rfl⟩
        · exact ⟨hs7_sp, rfl⟩
        · exact ⟨hs8_sp, rfl⟩
        · exact ⟨hs9_sp, rfl⟩
        · exact ⟨hs10_sp, rfl⟩
      by_cases hpp : nodeParentPayload a.preset refMem a cur = PAYLOAD_STATUS_FULL
      · have hne0 : ¬(s10.reg 15#5 ≠ 0#64) := Classical.not_not.mpr (hs10_x15_eq0.mpr hpp)
        have hag11 : StateAgrees e.canRead m11 s11 := hs11_step ▸ hag11
        have hs11_mem : s11.mem = refMem := by rw [hs11_eq, cpu_pc_branch_mem, hs10_mem]
        have hs11_pc : s11.pc = e.base + 0x38#64 := by
          simp only [hs11_eq, eq_false hne0, ite_false]; rw [cpuAdvance, hs10_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
        have hs11_x12 : s11.reg 12#5 = addr (blockNodeAddr a.preset refMem a (nodeParent a.preset refMem a cur)) := by
          rw [hs11_eq, cpu_pc_branch_reg]; exact hs10_x12
        have hs11_x13 : s11.reg 13#5 = BitVec.ofNat 64 bid := by rw [hs11_eq, cpu_pc_branch_reg]; exact hs10_x13
        have hs11_sp : s11.reg 2#5 = e.cpu.reg 2#5 := by rw [hs11_eq, cpu_pc_branch_reg]; exact hs10_sp
        have hs11_ra : s11.reg 1#5 = e.cpu.reg 1#5 := by rw [hs11_eq, cpu_pc_branch_reg]; exact hs10_ra
        have hs11_pres : ∀ r ∈ lp64dPreservedRegs, s11.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
          intro r hr; rw [hs11_eq, cpu_pc_branch_reg]; exact hs10_pres r hr
        have himg_s11 : ∀ i < 98, s11.mem (e.base + BitVec.ofNat 64 i) = linkedByte a.preset i := by
          intro i hi; rw [hs11_mem, ← hadm.memory]; exact himg i hi
        -- 0x38: ld x15, 0x110(x12)
        have hv_sz : BLOCK_NODE_PAYLOAD_VERIFIED + 8 ≤ blockNodeSize a.preset := by
          unfold BLOCK_NODE_PAYLOAD_VERIFIED; cases a.preset <;> decide
        have hv_fit := fits_node_field hfit_base hpar_cnt hv_sz
        have hv_al : (blockNodeAddr a.preset refMem a (nodeParent a.preset refMem a cur) + BLOCK_NODE_PAYLOAD_VERIFIED) % 8 = 0 := by
          have hm := blockNodeAddr_mod8 (p := a.preset) (m := refMem) (a := a) hstore_al hbo_al (nodeParent a.preset refMem a cur)
          unfold BLOCK_NODE_PAYLOAD_VERIFIED; omega
        have hv_addr : s11.reg 12#5 + BitVec.ofNat 64 (0x110#12 : BitVec 12).toNat =
            addr (blockNodeAddr a.preset refMem a (nodeParent a.preset refMem a cur) + BLOCK_NODE_PAYLOAD_VERIFIED) := by
          rw [hs11_x12, show (0x110#12 : BitVec 12).toNat = BLOCK_NODE_PAYLOAD_VERIFIED from by decide, addr_add_always]
        have hv_perm := canRead_node_field hread hfit_base hpar_cnt hv_sz
        obtain ⟨m12, hm12, hbd12, hag12⟩ := step_load8_imm a.preset m11 s11 e.base 0x38 (by decide) (by decide)
          0x11063783#32 (lw_38 a.preset) (not_rvc_38 a.preset) 0x110#12 12#5 15#5 i38 rfl (dec_38 m11 hbd11)
          (by decide) _ hv_fit hv_al hv_addr hag11 hbd11 hwin hba himg_s11 himgRead hpad hrw hs11_pc hv_perm
        obtain ⟨s12, hs12_step⟩ : ∃ s12, s12 = cpuStep s11 i38 := ⟨_, rfl⟩
        have hs12_eq : s12 = cpuPut (cpuAdvance s11 4) 15#5 (read64Mem s11.mem (s11.reg 12#5 + 0x110#64)) := hs12_step.trans (cpuStep_38 s11)
        have hag12 : StateAgrees e.canRead m12 s12 := by rw [hs12_eq]; exact hag12
        have hs12_mem : s12.mem = refMem := by rw [hs12_eq]; exact hs11_mem
        have hs12_pc : s12.pc = e.base + 0x3c#64 := by
          rw [hs12_eq, cpuPut, cpuAdvance, hs11_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
        have hs12_x12 : s12.reg 12#5 = addr (blockNodeAddr a.preset refMem a (nodeParent a.preset refMem a cur)) := by
          rw [hs12_eq, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs11_x12
        have hs12_x13 : s12.reg 13#5 = BitVec.ofNat 64 bid := by
          rw [hs12_eq, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs11_x13
        have hv_lt : nodePayloadVerified a.preset refMem a (nodeParent a.preset refMem a cur) < 2 ^ 64 :=
          nodePayloadVerified_lt a.preset refMem a _
        have hs12_x15 : s12.reg 15#5 = BitVec.ofNat 64 (nodePayloadVerified a.preset refMem a (nodeParent a.preset refMem a cur)) := by
          rw [hs12_eq, cpuPut_reg_eq _ (by decide)]
          have h110 : (0x110#64 : BitVec 64) = BitVec.ofNat 64 (0x110#12 : BitVec 12).toNat := by decide
          rw [h110, hv_addr, hs11_mem, addr]
          exact read64Mem_eq_ofNat_u64At refMem (blockNodeAddr a.preset refMem a (nodeParent a.preset refMem a cur) + BLOCK_NODE_PAYLOAD_VERIFIED) hv_fit
        have hs12_sp : s12.reg 2#5 = e.cpu.reg 2#5 := by
          rw [hs12_eq, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs11_sp
        have hs12_ra : s12.reg 1#5 = e.cpu.reg 1#5 := by
          rw [hs12_eq, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs11_ra
        have hs12_pres : ∀ r ∈ lp64dPreservedRegs, s12.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
          intro r hr; rw [hs12_eq, cpuPut_reg_ne _ (lp64dPreserved_ne_0 hr) (lp64dPreserved_ne_15 hr)]; exact hs11_pres r hr
        have himg_s12 : ∀ i < 98, s12.mem (e.base + BitVec.ofNat 64 i) = linkedByte a.preset i := by
          intro i hi; rw [hs12_mem, ← hadm.memory]; exact himg i hi
        -- 0x3c: c.beqz x15, +0x1c
        obtain ⟨m13, hm13, hbd13, hag13⟩ := step_cbeqz_reg a.preset m12 s12 e.base 0x3c (by decide) (by decide) (by decide)
          0xcf91#16 (lh_3c a.preset) (by decide) 14#8 7#3 15#5 rfl 0x1c#13 rfl 0x1c#64 rfl (by decide)
          i3c rfl (dec_3c m12 hbd12) hag12 hbd12 hwin hba himg_s12 himgRead hpad hs12_pc
        obtain ⟨s13, hs13_step⟩ : ∃ s13, s13 = cpuStep s12 i3c := ⟨_, rfl⟩
        have hs13_eq : s13 = if s12.reg 15#5 = 0#64 then { s12 with pc := s12.pc + 0x1c#64 } else cpuAdvance s12 2 := hs13_step.trans (cpuStep_3c s12)
        have hv0_iff : s12.reg 15#5 = 0#64 ↔ nodePayloadVerified a.preset refMem a (nodeParent a.preset refMem a cur) = 0 := by
          rw [hs12_x15]
          constructor
          · intro h
            have h' := congrArg BitVec.toNat h
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv_lt] at h'
            exact h'
          · intro h; rw [h]
        by_cases hv : nodePayloadVerified a.preset refMem a (nodeParent a.preset refMem a cur) = 0
        · have hvcond : s12.reg 15#5 = 0#64 := hv0_iff.mpr hv
          have hag13 : StateAgrees e.canRead m13 s13 := hs13_step ▸ hag13
          have hs13_mem : s13.mem = refMem := by rw [hs13_eq, cpu_pc_branch_mem, hs12_mem]
          have hs13_pc : s13.pc = e.base + 0x58#64 := by
            simp only [hs13_eq, eq_true hvcond, ite_true]; rw [hs12_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
          have hs13_sp : s13.reg 2#5 = e.cpu.reg 2#5 := by rw [hs13_eq, cpu_pc_branch_reg]; exact hs12_sp
          have hs13_ra : s13.reg 1#5 = e.cpu.reg 1#5 := by rw [hs13_eq, cpu_pc_branch_reg]; exact hs12_ra
          have hs13_pres : ∀ r ∈ lp64dPreservedRegs, s13.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
            intro r hr; rw [hs13_eq, cpu_pc_branch_reg]; exact hs12_pres r hr
          have himg_s13 : ∀ i < 98, s13.mem (e.base + BitVec.ofNat 64 i) = linkedByte a.preset i := by
            intro i hi; rw [hs13_mem, ← hadm.memory]; exact himg i hi
          obtain ⟨m14, hm14, hbd14, hag14⟩ := step_58 a.preset m13 s13 e.base hag13 hbd13 hwin hba himg_s13 himgRead hpad hs13_pc
          obtain ⟨s14, hs14_step⟩ : ∃ s14, s14 = cpuStep s13 i58 := ⟨_, rfl⟩
          have hs14_eq : s14 = cpuPut (cpuAdvance s13 4) 10#5 43#64 := hs14_step.trans (cpuStep_58 s13)
          have hag14 : StateAgrees e.canRead m14 s14 := by rw [hs14_eq]; exact hag14
          have hs14_mem : s14.mem = refMem := by rw [hs14_eq]; exact hs13_mem
          have hs14_pc : s14.pc = e.base + 0x5c#64 := by
            rw [hs14_eq, cpuPut, cpuAdvance, hs13_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
          have hs14_x10 : s14.reg 10#5 = 43#64 := by rw [hs14_eq, cpuPut_reg_eq _ (by decide)]
          have hs14_sp : s14.reg 2#5 = e.cpu.reg 2#5 := by
            rw [hs14_eq, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs13_sp
          have hs14_ra : s14.reg 1#5 = e.cpu.reg 1#5 := by
            rw [hs14_eq, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs13_ra
          have hs14_pres : ∀ r ∈ lp64dPreservedRegs, s14.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
            intro r hr; rw [hs14_eq, cpuPut_reg_ne _ (lp64dPreserved_ne_0 hr) (lp64dPreserved_ne_10 hr)]; exact hs13_pres r hr
          have himg_s14 : ∀ i < 98, s14.mem (e.base + BitVec.ofNat 64 i) = linkedByte a.preset i := by
            intro i hi; rw [hs14_mem, ← hadm.memory]; exact himg i hi
          obtain ⟨mf, hmf, _, hagf⟩ := step_ret_at a.preset m14 s14 e.base 0x5c (by decide) (by decide) (by decide)
            (lh_5c a.preset) hag14 hbd14 hwin hba himg_s14 himgRead hpad hs14_pc (hs14_ra ▸ hadm.raEven)
          obtain ⟨sf, hsf_step⟩ : ∃ sf, sf = cpuStep s14 iRet := ⟨_, rfl⟩
          have hsf_eq : sf = { s14 with pc := s14.reg 1#5 } := hsf_step.trans (cpuStep_ret s14)
          have hagf : StateAgrees e.canRead mf sf := hsf_step ▸ hagf
          let evsTail : List Event :=
            [{ pc := s11.pc, sp := s11.reg 2#5, accesses := dataAccessesAt s11 i38, target := none },
             { pc := s12.pc, sp := s12.reg 2#5, accesses := dataAccessesAt s12 i3c, target := none },
             { pc := s13.pc, sp := s13.reg 2#5, accesses := dataAccessesAt s13 i58, target := none },
             { pc := s14.pc, sp := s14.reg 2#5, accesses := dataAccessesAt s14 iRet, target := none }]
          have hwTail : SailWalk e.canRead m11 s11 mf sf evsTail :=
            .step rfl hm12 hs12_step hag12 (.step rfl hm13 hs13_step hag13
              (.step rfl hm14 hs14_step hag14 (.last rfl hmf hsf_step hagf)))
          have hwAll : SailWalk e.canRead m s mf sf (evsPre ++ evsTail) :=
            .step rfl hm1 hs1_step hag1 (.step rfl hm2 hs2_step hag2 (.step rfl hm3 hs3_step hag3
              (.step rfl hm4 hs4_step hag4 (.step rfl hm5 hs5_step hag5 (.step rfl hm6 hs6_step hag6
                (.step rfl hm7 hs7_step hag7 (.step rfl hm8 hs8_step hag8 (.step rfl hm9 hs9_step hag9
                  (.step rfl hm10 hs10_step hag10 (.step rfl hm11 hs11_step hag11 hwTail))))))))))
          refine ⟨mf, sf, evsPre ++ evsTail, hwAll, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [hsf_eq, cpu_with_pc_reg, hs14_x10]
            simp [walkGasLimit, hpar_none, hpp, hv, Status.INVALID_PARENT_PAYLOAD]
          · intro limit hlim
            simp [walkGasLimit, hpar_none, hpp, hv] at hlim
          · rw [hsf_eq]; exact hs14_mem
          · rw [hsf_eq]; exact hs14_ra
          · intro r hr; rw [hsf_eq, cpu_with_pc_reg]; exact hs14_pres r hr
          · rw [List.flatMap_append, hevsPre_acc]
            have htail_acc : evsTail.flatMap Event.accesses =
                [⟨false, addr (blockNodeAddr a.preset refMem a (nodeParent a.preset refMem a cur) + BLOCK_NODE_PAYLOAD_VERIFIED), 8⟩] := by
              simp only [evsTail, List.flatMap_cons, List.flatMap_nil, List.append_nil,
                dataAccessesAt]
              rw [show (0x110#64 : BitVec 64) = BitVec.ofNat 64 (0x110#12 : BitVec 12).toNat from by decide, hv_addr]
            rw [htail_acc]
            simp [loopAccesses, hpar_none, hpp, hv]
          · simp [evsPre, evsTail, loopSteps, hpar_none, hpp, hv]
          · intro ev hev
            rw [List.mem_append] at hev
            rcases hev with hp | ht
            · exact hevsPre_low ev hp
            · simp only [evsTail, List.mem_cons, List.not_mem_nil, or_false] at ht
              rcases ht with rfl | rfl | rfl | rfl
              · exact ⟨hs11_sp, rfl⟩
              · exact ⟨hs12_sp, rfl⟩
              · exact ⟨hs13_sp, rfl⟩
              · exact ⟨hs14_sp, rfl⟩
        · have hvcond : s12.reg 15#5 ≠ 0#64 := mt hv0_iff.mp hv
          have hag13 : StateAgrees e.canRead m13 s13 := hs13_step ▸ hag13
          have hs13_mem : s13.mem = refMem := by rw [hs13_eq, cpu_pc_branch_mem, hs12_mem]
          have hs13_pc : s13.pc = e.base + 0x3e#64 := by
            simp only [hs13_eq, eq_false hvcond, ite_false]; rw [cpuAdvance, hs12_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
          have hs13_x12 : s13.reg 12#5 = addr (blockNodeAddr a.preset refMem a (nodeParent a.preset refMem a cur)) := by
            rw [hs13_eq, cpu_pc_branch_reg]; exact hs12_x12
          have hs13_sp : s13.reg 2#5 = e.cpu.reg 2#5 := by rw [hs13_eq, cpu_pc_branch_reg]; exact hs12_sp
          have hs13_ra : s13.reg 1#5 = e.cpu.reg 1#5 := by rw [hs13_eq, cpu_pc_branch_reg]; exact hs12_ra
          have hs13_pres : ∀ r ∈ lp64dPreservedRegs, s13.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
            intro r hr; rw [hs13_eq, cpu_pc_branch_reg]; exact hs12_pres r hr
          have himg_s13 : ∀ i < 98, s13.mem (e.base + BitVec.ofNat 64 i) = linkedByte a.preset i := by
            intro i hi; rw [hs13_mem, ← hadm.memory]; exact himg i hi
          -- 0x3e: ld x13, 0x118(x12)
          have hgl_sz : BLOCK_NODE_GAS_LIMIT + 8 ≤ blockNodeSize a.preset := by
            unfold BLOCK_NODE_GAS_LIMIT; cases a.preset <;> decide
          have hgl_fit := fits_node_field hfit_base hpar_cnt hgl_sz
          have hgl_al : (blockNodeAddr a.preset refMem a (nodeParent a.preset refMem a cur) + BLOCK_NODE_GAS_LIMIT) % 8 = 0 := by
            have hm := blockNodeAddr_mod8 (p := a.preset) (m := refMem) (a := a) hstore_al hbo_al (nodeParent a.preset refMem a cur)
            unfold BLOCK_NODE_GAS_LIMIT; omega
          have hgl_addr : s13.reg 12#5 + BitVec.ofNat 64 (0x118#12 : BitVec 12).toNat =
              addr (blockNodeAddr a.preset refMem a (nodeParent a.preset refMem a cur) + BLOCK_NODE_GAS_LIMIT) := by
            rw [hs13_x12, show (0x118#12 : BitVec 12).toNat = BLOCK_NODE_GAS_LIMIT from by decide, addr_add_always]
          have hgl_perm := canRead_node_field hread hfit_base hpar_cnt hgl_sz
          obtain ⟨m14, hm14, hbd14, hag14⟩ := step_load8_imm a.preset m13 s13 e.base 0x3e (by decide) (by decide)
            0x11863683#32 (lw_3e a.preset) (not_rvc_3e a.preset) 0x118#12 12#5 13#5 i12 rfl (dec_12 m13 hbd13)
            (by decide) _ hgl_fit hgl_al hgl_addr hag13 hbd13 hwin hba himg_s13 himgRead hpad hrw hs13_pc hgl_perm
          obtain ⟨s14, hs14_step⟩ : ∃ s14, s14 = cpuStep s13 i12 := ⟨_, rfl⟩
          have hs14_eq : s14 = cpuPut (cpuAdvance s13 4) 13#5 (read64Mem s13.mem (s13.reg 12#5 + 0x118#64)) := hs14_step.trans (cpuStep_12 s13)
          have hag14 : StateAgrees e.canRead m14 s14 := by rw [hs14_eq]; exact hag14
          have hs14_mem : s14.mem = refMem := by rw [hs14_eq]; exact hs13_mem
          have hs14_pc : s14.pc = e.base + 0x42#64 := by
            rw [hs14_eq, cpuPut, cpuAdvance, hs13_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
          let p := nodeGasLimit a.preset refMem a (nodeParent a.preset refMem a cur)
          have hp_lt : p < 2 ^ 64 := nodeGasLimit_lt a.preset refMem a _
          have hs14_x13 : s14.reg 13#5 = BitVec.ofNat 64 p := by
            rw [hs14_eq, cpuPut_reg_eq _ (by decide)]
            have h118 : (0x118#64 : BitVec 64) = BitVec.ofNat 64 (0x118#12 : BitVec 12).toNat := by decide
            rw [h118, hgl_addr, hs13_mem, addr]
            exact read64Mem_eq_ofNat_u64At refMem (blockNodeAddr a.preset refMem a (nodeParent a.preset refMem a cur) + BLOCK_NODE_GAS_LIMIT) hgl_fit
          have hs14_sp : s14.reg 2#5 = e.cpu.reg 2#5 := by
            rw [hs14_eq, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs13_sp
          have hs14_ra : s14.reg 1#5 = e.cpu.reg 1#5 := by
            rw [hs14_eq, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs13_ra
          have hs14_pres : ∀ r ∈ lp64dPreservedRegs, s14.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
            intro r hr; rw [hs14_eq, cpuPut_reg_ne _ (lp64dPreserved_ne_0 hr) (lp64dPreserved_ne_13 hr)]; exact hs13_pres r hr
          have himg_s14 : ∀ i < 98, s14.mem (e.base + BitVec.ofNat 64 i) = linkedByte a.preset i := by
            intro i hi; rw [hs14_mem, ← hadm.memory]; exact himg i hi
          -- 0x42: srli x14, x13, 10
          obtain ⟨m15, hm15, hbd15, hag15⟩ := step_42 a.preset m14 s14 e.base hag14 hbd14 hwin hba himg_s14 himgRead hpad hs14_pc
          obtain ⟨s15, hs15_step⟩ : ∃ s15, s15 = cpuStep s14 i42 := ⟨_, rfl⟩
          have hs15_eq : s15 = cpuPut (cpuAdvance s14 4) 14#5 (s14.reg 13#5 >>> 10) := hs15_step.trans (cpuStep_42 s14)
          have hag15 : StateAgrees e.canRead m15 s15 := by rw [hs15_eq]; exact hag15
          have hs15_mem : s15.mem = refMem := by rw [hs15_eq]; exact hs14_mem
          have hs15_pc : s15.pc = e.base + 0x46#64 := by
            rw [hs15_eq, cpuPut, cpuAdvance, hs14_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
          have hs15_x13 : s15.reg 13#5 = BitVec.ofNat 64 p := by
            rw [hs15_eq, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs14_x13
          have hsub_lt : p / 1024 < 2 ^ 64 := by omega
          have hs15_x14 : s15.reg 14#5 = BitVec.ofNat 64 (p / 1024) := by
            rw [hs15_eq, cpuPut_reg_eq _ (by decide), hs14_x13]
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt hp_lt, Nat.mod_eq_of_lt hsub_lt, Nat.shiftRight_eq_div_pow]
          have hs15_sp : s15.reg 2#5 = e.cpu.reg 2#5 := by
            rw [hs15_eq, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs14_sp
          have hs15_ra : s15.reg 1#5 = e.cpu.reg 1#5 := by
            rw [hs15_eq, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs14_ra
          have hs15_pres : ∀ r ∈ lp64dPreservedRegs, s15.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
            intro r hr; rw [hs15_eq, cpuPut_reg_ne _ (lp64dPreserved_ne_0 hr) (lp64dPreserved_ne_14 hr)]; exact hs14_pres r hr
          have himg_s15 : ∀ i < 98, s15.mem (e.base + BitVec.ofNat 64 i) = linkedByte a.preset i := by
            intro i hi; rw [hs15_mem, ← hadm.memory]; exact himg i hi
          -- 0x46: c.beqz x14, +4 (if p/1024 = 0 skip 0x48, else execute 0x48: c.addi x14, -1)
          obtain ⟨m16, hm16, hbd16, hag16⟩ := step_cbeqz_reg a.preset m15 s15 e.base 0x46 (by decide) (by decide) (by decide)
            0xc311#16 (lh_46 a.preset) (by decide) 2#8 6#3 14#5 rfl 4#13 rfl 4#64 rfl (by decide)
            i46 rfl (dec_46 m15 hbd15) hag15 hbd15 hwin hba himg_s15 himgRead hpad hs15_pc
          obtain ⟨s16, hs16_step⟩ : ∃ s16, s16 = cpuStep s15 i46 := ⟨_, rfl⟩
          have hs16_eq : s16 = if s15.reg 14#5 = 0#64 then { s15 with pc := s15.pc + 4#64 } else cpuAdvance s15 2 := hs16_step.trans (cpuStep_46 s15)
          have hsub0_iff : s15.reg 14#5 = 0#64 ↔ p / 1024 = 0 := by
            rw [hs15_x14]
            constructor
            · intro h
              have h' := congrArg BitVec.toNat h
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsub_lt] at h'
              exact h'
            · intro h; rw [h]
          have hsat_join : ∃ m17 s17 evsSub,
              SailSeg e.canRead m15 s15 m17 s17 evsSub ∧
              ScalarBoard m17 ∧ StateAgrees e.canRead m17 s17 ∧
              s17.mem = refMem ∧ s17.pc = e.base + 0x4a#64 ∧
              s17.reg 13#5 = BitVec.ofNat 64 p ∧
              s17.reg 14#5 = BitVec.ofNat 64 (saturatingSub1 (p / 1024)) ∧
              s17.reg 2#5 = e.cpu.reg 2#5 ∧ s17.reg 1#5 = e.cpu.reg 1#5 ∧
              (∀ r ∈ lp64dPreservedRegs, s17.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
              evsSub.flatMap Event.accesses = [] ∧
              evsSub.length = 1 + (if p / 1024 = 0 then 0 else 1) ∧
              (∀ ev ∈ evsSub, ev.sp = e.cpu.reg 2#5 ∧ ev.target = none) := by
            by_cases hsub0 : p / 1024 = 0
            · have hcond : s15.reg 14#5 = 0#64 := hsub0_iff.mpr hsub0
              have hag16_s : StateAgrees e.canRead m16 s16 := hs16_step ▸ hag16
              refine ⟨m16, s16, [{ pc := s15.pc, sp := s15.reg 2#5, accesses := dataAccessesAt s15 i46, target := none }],
                .step rfl hm16 hs16_step hag16_s (.nil s16), hbd16, hag16_s, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · rw [hs16_eq, cpu_pc_branch_mem, hs15_mem]
              · simp only [hs16_eq, eq_true hcond, ite_true]; rw [hs15_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
              · rw [hs16_eq, cpu_pc_branch_reg]; exact hs15_x13
              · rw [hs16_eq, cpu_pc_branch_reg, hs15_x14, hsub0]; rfl
              · rw [hs16_eq, cpu_pc_branch_reg]; exact hs15_sp
              · rw [hs16_eq, cpu_pc_branch_reg]; exact hs15_ra
              · intro r hr; rw [hs16_eq, cpu_pc_branch_reg]; exact hs15_pres r hr
              · simp [dataAccessesAt]
              · simp [hsub0]
              · intro ev hev; simp only [List.mem_cons, List.not_mem_nil, or_false] at hev; subst hev; exact ⟨hs15_sp, rfl⟩
            · have hcond : s15.reg 14#5 ≠ 0#64 := mt hsub0_iff.mp hsub0
              have hag16 : StateAgrees e.canRead m16 s16 := hs16_step ▸ hag16
              have hs16_mem : s16.mem = refMem := by rw [hs16_eq, cpu_pc_branch_mem, hs15_mem]
              have hs16_pc : s16.pc = e.base + 0x48#64 := by
                simp only [hs16_eq, eq_false hcond, ite_false]; rw [cpuAdvance, hs15_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
              have hs16_x13 : s16.reg 13#5 = BitVec.ofNat 64 p := by rw [hs16_eq, cpu_pc_branch_reg]; exact hs15_x13
              have hs16_x14 : s16.reg 14#5 = BitVec.ofNat 64 (p / 1024) := by rw [hs16_eq, cpu_pc_branch_reg]; exact hs15_x14
              have hs16_sp : s16.reg 2#5 = e.cpu.reg 2#5 := by rw [hs16_eq, cpu_pc_branch_reg]; exact hs15_sp
              have hs16_ra : s16.reg 1#5 = e.cpu.reg 1#5 := by rw [hs16_eq, cpu_pc_branch_reg]; exact hs15_ra
              have hs16_pres : ∀ r ∈ lp64dPreservedRegs, s16.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
                intro r hr; rw [hs16_eq, cpu_pc_branch_reg]; exact hs15_pres r hr
              have himg_s16 : ∀ i < 98, s16.mem (e.base + BitVec.ofNat 64 i) = linkedByte a.preset i := by
                intro i hi; rw [hs16_mem, ← hadm.memory]; exact himg i hi
              obtain ⟨m17, hm17, hbd17, hag17⟩ := step_caddi_m1 a.preset m16 s16 e.base 0x48 (by decide) (by decide) (by decide)
                0x177d#16 (lh_48 a.preset) (by decide) 14#5 i48 rfl (dec_48 m16 hbd16) hag16 hbd16 hwin hba himg_s16 himgRead hpad hs16_pc
              obtain ⟨s17, hs17_step⟩ : ∃ s17, s17 = cpuStep s16 i48 := ⟨_, rfl⟩
              have hs17_eq : s17 = cpuPut (cpuAdvance s16 2) 14#5 (s16.reg 14#5 + 0xffffffffffffffff#64) := hs17_step.trans (cpuStep_48 s16)
              have hag17 : StateAgrees e.canRead m17 s17 := by rw [hs17_eq]; exact hag17
              refine ⟨m17, s17,
                [{ pc := s15.pc, sp := s15.reg 2#5, accesses := dataAccessesAt s15 i46, target := none },
                 { pc := s16.pc, sp := s16.reg 2#5, accesses := dataAccessesAt s16 i48, target := none }],
                .step rfl hm16 hs16_step hag16 (.step rfl hm17 hs17_step hag17 (.nil s17)), hbd17, hag17, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · rw [hs17_eq]; exact hs16_mem
              · rw [hs17_eq, cpuPut, cpuAdvance, hs16_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
              · rw [hs17_eq, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs16_x13
              · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hsub0
                rw [hs17_eq, cpuPut_reg_eq _ (by decide), hs16_x14, hk, bitvec_succ_add_neg1]
                simp [saturatingSub1]
              · rw [hs17_eq, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs16_sp
              · rw [hs17_eq, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs16_ra
              · intro r hr; rw [hs17_eq, cpuPut_reg_ne _ (lp64dPreserved_ne_0 hr) (lp64dPreserved_ne_14 hr)]; exact hs16_pres r hr
              · simp [dataAccessesAt]
              · simp [hsub0]
              · intro ev hev
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
                rcases hev with rfl | rfl
                · exact ⟨hs15_sp, rfl⟩
                · exact ⟨hs16_sp, rfl⟩
          -- Continue from s17 at 0x4a
          obtain ⟨m17, s17, evsSub, hsegSub, hbd17, hag17, hs17_mem, hs17_pc, hs17_x13, hs17_x14,
            hs17_sp, hs17_ra, hs17_pres, hevsSub_acc, hevsSub_len, hevsSub_low⟩ := hsat_join
          have himg_s17 : ∀ i < 98, s17.mem (e.base + BitVec.ofNat 64 i) = linkedByte a.preset i := by
            intro i hi; rw [hs17_mem, ← hadm.memory]; exact himg i hi
          -- 0x4a: c.add x14, x13
          obtain ⟨m18, hm18, hbd18, hag18⟩ := step_cadd_reg a.preset m17 s17 e.base 0x4a (by decide) (by decide) (by decide)
            0x9736#16 (lh_4a a.preset) (by decide) 14#5 13#5 i4a rfl (dec_4a m17 hbd17) hag17 hbd17 hwin hba himg_s17 himgRead hpad hs17_pc
          obtain ⟨s18, hs18_step⟩ : ∃ s18, s18 = cpuStep s17 i4a := ⟨_, rfl⟩
          have hs18_eq : s18 = cpuPut (cpuAdvance s17 2) 14#5 (s17.reg 14#5 + s17.reg 13#5) := hs18_step.trans (cpuStep_4a s17)
          have hag18 : StateAgrees e.canRead m18 s18 := by rw [hs18_eq]; exact hag18
          have hs18_mem : s18.mem = refMem := by rw [hs18_eq]; exact hs17_mem
          have hs18_pc : s18.pc = e.base + 0x4c#64 := by
            rw [hs18_eq, cpuPut, cpuAdvance, hs17_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
          have hs18_x13 : s18.reg 13#5 = BitVec.ofNat 64 p := by
            rw [hs18_eq, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs17_x13
          let lim := p + saturatingSub1 (p / 1024)
          have hs18_x14 : s18.reg 14#5 = BitVec.ofNat 64 lim := by
            rw [hs18_eq, cpuPut_reg_eq _ (by decide), hs17_x14, hs17_x13, ← BitVec.ofNat_add, Nat.add_comm]
          have hs18_sp : s18.reg 2#5 = e.cpu.reg 2#5 := by
            rw [hs18_eq, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs17_sp
          have hs18_ra : s18.reg 1#5 = e.cpu.reg 1#5 := by
            rw [hs18_eq, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs17_ra
          have hs18_pres : ∀ r ∈ lp64dPreservedRegs, s18.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
            intro r hr; rw [hs18_eq, cpuPut_reg_ne _ (lp64dPreserved_ne_0 hr) (lp64dPreserved_ne_14 hr)]; exact hs17_pres r hr
          have himg_s18 : ∀ i < 98, s18.mem (e.base + BitVec.ofNat 64 i) = linkedByte a.preset i := by
            intro i hi; rw [hs18_mem, ← hadm.memory]; exact himg i hi
          -- 0x4c: bltu x14, x13, +0x12
          obtain ⟨m19, hm19, hbd19, hag19⟩ := step_4c a.preset m18 s18 e.base hag18 hbd18 hwin hba himg_s18 himgRead hpad hs18_pc
          obtain ⟨s19, hs19_step⟩ : ∃ s19, s19 = cpuStep s18 i4c := ⟨_, rfl⟩
          have hs19_eq : s19 = if (s18.reg 14#5).toNat < (s18.reg 13#5).toNat then { s18 with pc := s18.pc + 0x12#64 } else cpuAdvance s18 4 := hs19_step.trans (cpuStep_4c s18)
          have hag19 : StateAgrees e.canRead m19 s19 := hs19_step ▸ hag19
          have hsat_lt : saturatingSub1 (p / 1024) < 2 ^ 64 := by unfold saturatingSub1; split <;> omega
          have hovf_iff : (s18.reg 14#5).toNat < (s18.reg 13#5).toNat ↔ ¬ lim < 2 ^ 64 := by
            rw [hs18_x14, hs18_x13, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp_lt]
            constructor
            · intro hlt hfit
              rw [Nat.mod_eq_of_lt hfit] at hlt
              change p + saturatingSub1 (p / 1024) < p at hlt
              omega
            · intro hnof
              have hge : 2 ^ 64 ≤ lim := Nat.le_of_not_lt hnof
              have hlt2 : lim < 2 ^ 64 + p := by dsimp only [lim]; omega
              have hmod : lim % 2 ^ 64 = lim - 2 ^ 64 := by
                rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
              rw [hmod]; omega
          let evsMid : List Event :=
            [{ pc := s11.pc, sp := s11.reg 2#5, accesses := dataAccessesAt s11 i38, target := none },
             { pc := s12.pc, sp := s12.reg 2#5, accesses := dataAccessesAt s12 i3c, target := none },
             { pc := s13.pc, sp := s13.reg 2#5, accesses := dataAccessesAt s13 i12, target := none },
             { pc := s14.pc, sp := s14.reg 2#5, accesses := dataAccessesAt s14 i42, target := none }] ++ evsSub ++
            [{ pc := s17.pc, sp := s17.reg 2#5, accesses := dataAccessesAt s17 i4a, target := none },
             { pc := s18.pc, sp := s18.reg 2#5, accesses := dataAccessesAt s18 i4c, target := none }]
          have hevsMid_acc : evsMid.flatMap Event.accesses =
              [⟨false, addr (blockNodeAddr a.preset refMem a (nodeParent a.preset refMem a cur) + BLOCK_NODE_PAYLOAD_VERIFIED), 8⟩,
               ⟨false, addr (blockNodeAddr a.preset refMem a (nodeParent a.preset refMem a cur) + BLOCK_NODE_GAS_LIMIT), 8⟩] := by
            simp only [evsMid, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
              hevsSub_acc, dataAccessesAt]
            rw [show (0x110#64 : BitVec 64) = BitVec.ofNat 64 (0x110#12 : BitVec 12).toNat from by decide, hv_addr,
              show (0x118#64 : BitVec 64) = BitVec.ofNat 64 (0x118#12 : BitVec 12).toNat from by decide, hgl_addr]
            cases a.preset <;> rfl
          have hevsMid_len : evsMid.length = 7 + (if p / 1024 = 0 then 0 else 1) := by
            simp only [evsMid, List.length_append, List.length_cons, List.length_nil, hevsSub_len]; omega
          have hevsMid_low : ∀ ev ∈ evsMid, ev.sp = e.cpu.reg 2#5 ∧ ev.target = none := by
            intro ev hev
            simp only [evsMid, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
            rcases hev with ((rfl | rfl | rfl | rfl) | hs) | (rfl | rfl)
            · exact ⟨hs11_sp, rfl⟩
            · exact ⟨hs12_sp, rfl⟩
            · exact ⟨hs13_sp, rfl⟩
            · exact ⟨hs14_sp, rfl⟩
            · exact hevsSub_low ev hs
            · exact ⟨hs17_sp, rfl⟩
            · exact ⟨hs18_sp, rfl⟩
          have hsegMid_fn : ∀ {mf sf evsEnd}, SailWalk e.canRead m19 s19 mf sf evsEnd →
              SailWalk e.canRead m s mf sf (evsPre ++ (evsMid ++ evsEnd)) := fun {mf sf evsEnd} hwEnd => by
            have hw17 : SailWalk e.canRead m17 s17 mf sf
                ([{ pc := s17.pc, sp := s17.reg 2#5, accesses := dataAccessesAt s17 i4a, target := none },
                  { pc := s18.pc, sp := s18.reg 2#5, accesses := dataAccessesAt s18 i4c, target := none }] ++ evsEnd) :=
              .step rfl hm18 hs18_step hag18 (.step rfl hm19 hs19_step hag19 hwEnd)
            have hw15 := hsegSub.toWalk hw17
            have hw11 : SailWalk e.canRead m11 s11 mf sf (evsMid ++ evsEnd) := by
              simpa [evsMid, List.append_assoc] using
                (.step rfl hm12 hs12_step hag12 (.step rfl hm13 hs13_step hag13
                  (.step rfl hm14 hs14_step hag14 (.step rfl hm15 hs15_step hag15 hw15))))
            exact .step rfl hm1 hs1_step hag1 (.step rfl hm2 hs2_step hag2 (.step rfl hm3 hs3_step hag3
              (.step rfl hm4 hs4_step hag4 (.step rfl hm5 hs5_step hag5 (.step rfl hm6 hs6_step hag6
                (.step rfl hm7 hs7_step hag7 (.step rfl hm8 hs8_step hag8 (.step rfl hm9 hs9_step hag9
                  (.step rfl hm10 hs10_step hag10 (.step rfl hm11 hs11_step hag11 hw11))))))))))
          by_cases hfit_lim : lim < 2 ^ 64
          · -- No overflow: fall through to 0x50 -> 0x52 -> 0x54 -> 0x56
            have hnb : ¬((s18.reg 14#5).toNat < (s18.reg 13#5).toNat) := fun h => hovf_iff.mp h hfit_lim
            have hs19_mem : s19.mem = refMem := by rw [hs19_eq, cpu_pc_branch_mem, hs18_mem]
            have hs19_pc : s19.pc = e.base + 0x50#64 := by
              simp only [hs19_eq, eq_false hnb, ite_false]; rw [cpuAdvance, hs18_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
            have hs19_x14 : s19.reg 14#5 = BitVec.ofNat 64 lim := by rw [hs19_eq, cpu_pc_branch_reg]; exact hs18_x14
            have hs19_sp : s19.reg 2#5 = e.cpu.reg 2#5 := by rw [hs19_eq, cpu_pc_branch_reg]; exact hs18_sp
            have hs19_ra : s19.reg 1#5 = e.cpu.reg 1#5 := by rw [hs19_eq, cpu_pc_branch_reg]; exact hs18_ra
            have hs19_pres : ∀ r ∈ lp64dPreservedRegs, s19.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
              intro r hr; rw [hs19_eq, cpu_pc_branch_reg]; exact hs18_pres r hr
            have himg_s19 : ∀ i < 98, s19.mem (e.base + BitVec.ofNat 64 i) = linkedByte a.preset i := by
              intro i hi; rw [hs19_mem, ← hadm.memory]; exact himg i hi
            obtain ⟨m20, hm20, hbd20, hag20⟩ := step_cmv_reg a.preset m19 s19 e.base 0x50 (by decide) (by decide) (by decide)
              0x86ba#16 (lh_50 a.preset) (by decide) 13#5 14#5 i50 rfl (dec_50 m19 hbd19) hag19 hbd19 hwin hba himg_s19 himgRead hpad hs19_pc
            obtain ⟨s20, hs20_step⟩ : ∃ s20, s20 = cpuStep s19 i50 := ⟨_, rfl⟩
            have hs20_eq : s20 = cpuPut (cpuAdvance s19 2) 13#5 (s19.reg 14#5) := hs20_step.trans (cpuStep_50 s19)
            have hag20 : StateAgrees e.canRead m20 s20 := by rw [hs20_eq]; exact hag20
            have hs20_mem : s20.mem = refMem := by rw [hs20_eq]; exact hs19_mem
            have hs20_pc : s20.pc = e.base + 0x52#64 := by
              rw [hs20_eq, cpuPut, cpuAdvance, hs19_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
            have hs20_x13 : s20.reg 13#5 = BitVec.ofNat 64 lim := by
              rw [hs20_eq, cpuPut_reg_eq _ (by decide)]; exact hs19_x14
            have hs20_sp : s20.reg 2#5 = e.cpu.reg 2#5 := by
              rw [hs20_eq, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs19_sp
            have hs20_ra : s20.reg 1#5 = e.cpu.reg 1#5 := by
              rw [hs20_eq, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs19_ra
            have hs20_pres : ∀ r ∈ lp64dPreservedRegs, s20.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
              intro r hr; rw [hs20_eq, cpuPut_reg_ne _ (lp64dPreserved_ne_0 hr) (lp64dPreserved_ne_13 hr)]; exact hs19_pres r hr
            have himg_s20 : ∀ i < 98, s20.mem (e.base + BitVec.ofNat 64 i) = linkedByte a.preset i := by
              intro i hi; rw [hs20_mem, ← hadm.memory]; exact himg i hi
            obtain ⟨m21, hm21, hbd21, hag21⟩ := step_cmv_reg a.preset m20 s20 e.base 0x52 (by decide) (by decide) (by decide)
              0x85b6#16 (lh_52 a.preset) (by decide) 11#5 13#5 i52 rfl (dec_52 m20 hbd20) hag20 hbd20 hwin hba himg_s20 himgRead hpad hs20_pc
            obtain ⟨s21, hs21_step⟩ : ∃ s21, s21 = cpuStep s20 i52 := ⟨_, rfl⟩
            have hs21_eq : s21 = cpuPut (cpuAdvance s20 2) 11#5 (s20.reg 13#5) := hs21_step.trans (cpuStep_52 s20)
            have hag21 : StateAgrees e.canRead m21 s21 := by rw [hs21_eq]; exact hag21
            have hs21_mem : s21.mem = refMem := by rw [hs21_eq]; exact hs20_mem
            have hs21_pc : s21.pc = e.base + 0x54#64 := by
              rw [hs21_eq, cpuPut, cpuAdvance, hs20_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
            have hs21_x11 : s21.reg 11#5 = BitVec.ofNat 64 lim := by
              rw [hs21_eq, cpuPut_reg_eq _ (by decide)]; exact hs20_x13
            have hs21_sp : s21.reg 2#5 = e.cpu.reg 2#5 := by
              rw [hs21_eq, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs20_sp
            have hs21_ra : s21.reg 1#5 = e.cpu.reg 1#5 := by
              rw [hs21_eq, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs20_ra
            have hs21_pres : ∀ r ∈ lp64dPreservedRegs, s21.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
              intro r hr; rw [hs21_eq, cpuPut_reg_ne _ (lp64dPreserved_ne_0 hr) (lp64dPreserved_ne_11 hr)]; exact hs20_pres r hr
            have himg_s21 : ∀ i < 98, s21.mem (e.base + BitVec.ofNat 64 i) = linkedByte a.preset i := by
              intro i hi; rw [hs21_mem, ← hadm.memory]; exact himg i hi
            obtain ⟨m22, hm22, hbd22, hag22⟩ := step_cli_reg a.preset m21 s21 e.base 0x54 (by decide) (by decide) (by decide)
              0x4501#16 (lh_54 a.preset) (by decide) 0#6 10#5 i54 rfl (dec_54 m21 hbd21) hag21 hbd21 hwin hba himg_s21 himgRead hpad hs21_pc
            obtain ⟨s22, hs22_step⟩ : ∃ s22, s22 = cpuStep s21 i54 := ⟨_, rfl⟩
            have hs22_eq : s22 = cpuPut (cpuAdvance s21 2) 10#5 0#64 := hs22_step.trans (cpuStep_54 s21)
            have hag22 : StateAgrees e.canRead m22 s22 := by rw [hs22_eq]; exact hag22
            have hs22_mem : s22.mem = refMem := by rw [hs22_eq]; exact hs21_mem
            have hs22_pc : s22.pc = e.base + 0x56#64 := by
              rw [hs22_eq, cpuPut, cpuAdvance, hs21_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
            have hs22_x10 : s22.reg 10#5 = 0#64 := by rw [hs22_eq, cpuPut_reg_eq _ (by decide)]
            have hs22_x11 : s22.reg 11#5 = BitVec.ofNat 64 lim := by
              rw [hs22_eq, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs21_x11
            have hs22_sp : s22.reg 2#5 = e.cpu.reg 2#5 := by
              rw [hs22_eq, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs21_sp
            have hs22_ra : s22.reg 1#5 = e.cpu.reg 1#5 := by
              rw [hs22_eq, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs21_ra
            have hs22_pres : ∀ r ∈ lp64dPreservedRegs, s22.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
              intro r hr; rw [hs22_eq, cpuPut_reg_ne _ (lp64dPreserved_ne_0 hr) (lp64dPreserved_ne_10 hr)]; exact hs21_pres r hr
            have himg_s22 : ∀ i < 98, s22.mem (e.base + BitVec.ofNat 64 i) = linkedByte a.preset i := by
              intro i hi; rw [hs22_mem, ← hadm.memory]; exact himg i hi
            obtain ⟨mf, hmf, _, hagf⟩ := step_ret_at a.preset m22 s22 e.base 0x56 (by decide) (by decide) (by decide)
              (lh_56 a.preset) hag22 hbd22 hwin hba himg_s22 himgRead hpad hs22_pc (hs22_ra ▸ hadm.raEven)
            obtain ⟨sf, hsf_step⟩ : ∃ sf, sf = cpuStep s22 iRet := ⟨_, rfl⟩
            have hsf_eq : sf = { s22 with pc := s22.reg 1#5 } := hsf_step.trans (cpuStep_ret s22)
            have hagf : StateAgrees e.canRead mf sf := hsf_step ▸ hagf
            let evsEnd : List Event :=
              [{ pc := s19.pc, sp := s19.reg 2#5, accesses := dataAccessesAt s19 i50, target := none },
               { pc := s20.pc, sp := s20.reg 2#5, accesses := dataAccessesAt s20 i52, target := none },
               { pc := s21.pc, sp := s21.reg 2#5, accesses := dataAccessesAt s21 i54, target := none },
               { pc := s22.pc, sp := s22.reg 2#5, accesses := dataAccessesAt s22 iRet, target := none }]
            have hwEnd : SailWalk e.canRead m19 s19 mf sf evsEnd :=
              .step rfl hm20 hs20_step hag20 (.step rfl hm21 hs21_step hag21
                (.step rfl hm22 hs22_step hag22 (.last rfl hmf hsf_step hagf)))
            refine ⟨mf, sf, evsPre ++ (evsMid ++ evsEnd), hsegMid_fn hwEnd, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · rw [hsf_eq, cpu_with_pc_reg, hs22_x10]
              simp [walkGasLimit, hpar_none, hpp, hv, maxGasLimitAfterNat, p, lim, hfit_lim, Status.OK]
            · intro limit hlim
              simp [walkGasLimit, hpar_none, hpp, hv, maxGasLimitAfterNat, p, lim, hfit_lim] at hlim
              subst hlim
              rw [hsf_eq, cpu_with_pc_reg, hs22_x11]
            · rw [hsf_eq]; exact hs22_mem
            · rw [hsf_eq]; exact hs22_ra
            · intro r hr; rw [hsf_eq, cpu_with_pc_reg]; exact hs22_pres r hr
            · rw [List.flatMap_append, List.flatMap_append, hevsPre_acc, hevsMid_acc]
              have hend_acc : evsEnd.flatMap Event.accesses = [] := by simp [evsEnd, dataAccessesAt]
              rw [hend_acc, List.append_nil]
              simp [loopAccesses, hpar_none, hpp, hv]
            · simp only [evsPre, evsMid, evsEnd, List.length_append, List.length_cons, List.length_nil, hevsMid_len,
                loopSteps, hpar_none, hpp, hv, p, lim, hfit_lim, ite_false, ite_true]
              omega
            · intro ev hev
              rw [List.mem_append, List.mem_append] at hev
              rcases hev with hp | (hm | he)
              · exact hevsPre_low ev hp
              · exact hevsMid_low ev hm
              · simp only [evsEnd, List.mem_cons, List.not_mem_nil, or_false] at he
                rcases he with rfl | rfl | rfl | rfl
                · exact ⟨hs19_sp, rfl⟩
                · exact ⟨hs20_sp, rfl⟩
                · exact ⟨hs21_sp, rfl⟩
                · exact ⟨hs22_sp, rfl⟩
          · -- Overflow: taken to 0x5e -> 0x60
            have hbt : (s18.reg 14#5).toNat < (s18.reg 13#5).toNat := hovf_iff.mpr hfit_lim
            have hs19_mem : s19.mem = refMem := by rw [hs19_eq, cpu_pc_branch_mem, hs18_mem]
            have hs19_pc : s19.pc = e.base + 0x5e#64 := by
              simp only [hs19_eq, eq_true hbt, ite_true]; rw [hs18_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
            have hs19_sp : s19.reg 2#5 = e.cpu.reg 2#5 := by rw [hs19_eq, cpu_pc_branch_reg]; exact hs18_sp
            have hs19_ra : s19.reg 1#5 = e.cpu.reg 1#5 := by rw [hs19_eq, cpu_pc_branch_reg]; exact hs18_ra
            have hs19_pres : ∀ r ∈ lp64dPreservedRegs, s19.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
              intro r hr; rw [hs19_eq, cpu_pc_branch_reg]; exact hs18_pres r hr
            have himg_s19 : ∀ i < 98, s19.mem (e.base + BitVec.ofNat 64 i) = linkedByte a.preset i := by
              intro i hi; rw [hs19_mem, ← hadm.memory]; exact himg i hi
            obtain ⟨m20, hm20, hbd20, hag20⟩ := step_cli_reg a.preset m19 s19 e.base 0x5e (by decide) (by decide) (by decide)
              0x4511#16 (lh_5e a.preset) (by decide) 4#6 10#5 i5e rfl (dec_5e m19 hbd19) hag19 hbd19 hwin hba himg_s19 himgRead hpad hs19_pc
            obtain ⟨s20, hs20_step⟩ : ∃ s20, s20 = cpuStep s19 i5e := ⟨_, rfl⟩
            have hs20_eq : s20 = cpuPut (cpuAdvance s19 2) 10#5 4#64 := hs20_step.trans (cpuStep_5e s19)
            have hag20 : StateAgrees e.canRead m20 s20 := by rw [hs20_eq]; exact hag20
            have hs20_mem : s20.mem = refMem := by rw [hs20_eq]; exact hs19_mem
            have hs20_pc : s20.pc = e.base + 0x60#64 := by
              rw [hs20_eq, cpuPut, cpuAdvance, hs19_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
            have hs20_x10 : s20.reg 10#5 = 4#64 := by rw [hs20_eq, cpuPut_reg_eq _ (by decide)]
            have hs20_sp : s20.reg 2#5 = e.cpu.reg 2#5 := by
              rw [hs20_eq, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs19_sp
            have hs20_ra : s20.reg 1#5 = e.cpu.reg 1#5 := by
              rw [hs20_eq, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs19_ra
            have hs20_pres : ∀ r ∈ lp64dPreservedRegs, s20.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
              intro r hr; rw [hs20_eq, cpuPut_reg_ne _ (lp64dPreserved_ne_0 hr) (lp64dPreserved_ne_10 hr)]; exact hs19_pres r hr
            have himg_s20 : ∀ i < 98, s20.mem (e.base + BitVec.ofNat 64 i) = linkedByte a.preset i := by
              intro i hi; rw [hs20_mem, ← hadm.memory]; exact himg i hi
            obtain ⟨mf, hmf, _, hagf⟩ := step_ret_at a.preset m20 s20 e.base 0x60 (by decide) (by decide) (by decide)
              (lh_60 a.preset) hag20 hbd20 hwin hba himg_s20 himgRead hpad hs20_pc (hs20_ra ▸ hadm.raEven)
            obtain ⟨sf, hsf_step⟩ : ∃ sf, sf = cpuStep s20 iRet := ⟨_, rfl⟩
            have hsf_eq : sf = { s20 with pc := s20.reg 1#5 } := hsf_step.trans (cpuStep_ret s20)
            have hagf : StateAgrees e.canRead mf sf := hsf_step ▸ hagf
            let evsEnd : List Event :=
              [{ pc := s19.pc, sp := s19.reg 2#5, accesses := dataAccessesAt s19 i5e, target := none },
               { pc := s20.pc, sp := s20.reg 2#5, accesses := dataAccessesAt s20 iRet, target := none }]
            have hwEnd : SailWalk e.canRead m19 s19 mf sf evsEnd :=
              .step rfl hm20 hs20_step hag20 (.last rfl hmf hsf_step hagf)
            refine ⟨mf, sf, evsPre ++ (evsMid ++ evsEnd), hsegMid_fn hwEnd, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · rw [hsf_eq, cpu_with_pc_reg, hs20_x10]
              simp [walkGasLimit, hpar_none, hpp, hv, maxGasLimitAfterNat, p, lim, hfit_lim, Status.INVALID_OVERFLOW]
            · intro limit hlim
              simp [walkGasLimit, hpar_none, hpp, hv, maxGasLimitAfterNat, p, lim, hfit_lim] at hlim
            · rw [hsf_eq]; exact hs20_mem
            · rw [hsf_eq]; exact hs20_ra
            · intro r hr; rw [hsf_eq, cpu_with_pc_reg]; exact hs20_pres r hr
            · rw [List.flatMap_append, List.flatMap_append, hevsPre_acc, hevsMid_acc]
              have hend_acc : evsEnd.flatMap Event.accesses = [] := by simp [evsEnd, dataAccessesAt]
              rw [hend_acc, List.append_nil]
              simp [loopAccesses, hpar_none, hpp, hv]
            · simp only [evsPre, evsMid, evsEnd, List.length_append, List.length_cons, List.length_nil, hevsMid_len,
                loopSteps, hpar_none, hpp, hv, p, lim, hfit_lim, ite_false, ite_true]
              omega
            · intro ev hev
              rw [List.mem_append, List.mem_append] at hev
              rcases hev with hp | (hm | he)
              · exact hevsPre_low ev hp
              · exact hevsMid_low ev hm
              · simp only [evsEnd, List.mem_cons, List.not_mem_nil, or_false] at he
                rcases he with rfl | rfl
                · exact ⟨hs19_sp, rfl⟩
                · exact ⟨hs20_sp, rfl⟩
      · -- Recurse back to 0x16 with par < cur
        have hne0 : s10.reg 15#5 ≠ 0#64 := mt hs10_x15_eq0.mp hpp
        have hag11 : StateAgrees e.canRead m11 s11 := hs11_step ▸ hag11
        have hs11_mem : s11.mem = refMem := by rw [hs11_eq, cpu_pc_branch_mem, hs10_mem]
        have hs11_pc : s11.pc = e.base + 0x16#64 := by
          simp only [hs11_eq, eq_true hne0, ite_true]; rw [hs10_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
        have hs11_x10 : s11.reg 10#5 = addr a.store := by rw [hs11_eq, cpu_pc_branch_reg]; exact hs10_x10
        have hs11_x12 : s11.reg 12#5 = addr (blockNodeAddr a.preset refMem a (nodeParent a.preset refMem a cur)) := by
          rw [hs11_eq, cpu_pc_branch_reg]; exact hs10_x12
        have hs11_x13 : s11.reg 13#5 = BitVec.ofNat 64 bid := by rw [hs11_eq, cpu_pc_branch_reg]; exact hs10_x13
        have hs11_sp : s11.reg 2#5 = e.cpu.reg 2#5 := by rw [hs11_eq, cpu_pc_branch_reg]; exact hs10_sp
        have hs11_ra : s11.reg 1#5 = e.cpu.reg 1#5 := by rw [hs11_eq, cpu_pc_branch_reg]; exact hs10_ra
        have hs11_pres : ∀ r ∈ lp64dPreservedRegs, s11.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
          intro r hr; rw [hs11_eq, cpu_pc_branch_reg]; exact hs10_pres r hr
        obtain ⟨mf, sf, evsRest, hwRest, hstRest, hlimRest, hmemRest, hraRest, hpresRest,
          haccRest, hlenRest, hlowRest⟩ :=
          ih (nodeParent a.preset refMem a cur) hpar_lt hpar_cnt m11 s11 bid hbid_lt hag11 hbd11
            hs11_mem hs11_pc hs11_x10 hs11_x12 hs11_x13 hs11_sp hs11_ra hs11_pres
        have hwAll : SailWalk e.canRead m s mf sf (evsPre ++ evsRest) :=
          .step rfl hm1 hs1_step hag1 (.step rfl hm2 hs2_step hag2 (.step rfl hm3 hs3_step hag3
            (.step rfl hm4 hs4_step hag4 (.step rfl hm5 hs5_step hag5 (.step rfl hm6 hs6_step hag6
              (.step rfl hm7 hs7_step hag7 (.step rfl hm8 hs8_step hag8 (.step rfl hm9 hs9_step hag9
                (.step rfl hm10 hs10_step hag10 (.step rfl hm11 hs11_step hag11 hwRest))))))))))
        refine ⟨mf, sf, evsPre ++ evsRest, hwAll, ?_, ?_, hmemRest, hraRest, hpresRest, ?_, ?_, ?_⟩
        · have hfg := (walkGasLimit_fuel_ge (bid := bid) hent0 _ hpar_cnt cur hpar_lt).symm
          have hstep : walkGasLimit refMem a bid (cur + 1) cur =
              walkGasLimit refMem a bid (nodeParent a.preset refMem a cur + 1) (nodeParent a.preset refMem a cur) := by
            conv => lhs; unfold walkGasLimit
            simp only [hpar_none, hpp, ite_false, ← hfg]
          rw [hstep, hstRest]
        · intro limit hlim
          have hfg := (walkGasLimit_fuel_ge (bid := bid) hent0 _ hpar_cnt cur hpar_lt).symm
          have hstep : walkGasLimit refMem a bid (cur + 1) cur =
              walkGasLimit refMem a bid (nodeParent a.preset refMem a cur + 1) (nodeParent a.preset refMem a cur) := by
            conv => lhs; unfold walkGasLimit
            simp only [hpar_none, hpp, ite_false, ← hfg]
          rw [hstep] at hlim
          exact hlimRest limit hlim
        · rw [List.flatMap_append, hevsPre_acc, haccRest]
          have hfg := loopAccesses_fuel_ge hent0
            _ hpar_cnt (nodeParent a.preset refMem a cur + 1) cur (by omega) hpar_lt
          rw [hfg]
          simp [loopAccesses, hpar_none, hpp]
        · rw [List.length_append, hlenRest]
          have hfg := loopSteps_fuel_ge hent0
            _ hpar_cnt (nodeParent a.preset refMem a cur + 1) cur (by omega) hpar_lt
          rw [hfg]
          simp [evsPre, loopSteps, hpar_none, hpp]
        · intro ev hev
          rw [List.mem_append] at hev
          rcases hev with hp | hr
          · exact hevsPre_low ev hp
          · exact hlowRest ev hr

private theorem eval_fn (e : Env) (refMem : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry refMem a) (hvar : VariantMatch e a.preset)
    (hadm : Admissible (argsList a) (spec.stackBound .riscv64 refMem a)
      (spec.readable refMem a) (spec.writable refMem a) e refMem) :
    ∃ mf sf evs,
      SailWalk e.canRead e.sail e.cpu mf sf evs ∧
      (sf.reg 10#5).toNat =
        (match expectedResult refMem a with
         | .ok _ => Status.OK
         | .error code => code) ∧
      (∀ limit, expectedResult refMem a = .ok limit → sf.reg 11#5 = BitVec.ofNat 64 limit) ∧
      sf.mem = refMem ∧
      Returned e ⟨mf, sf⟩ ∧
      evs.flatMap Event.accesses = expectedAccesses refMem a ∧
      evs.length = expectedSteps refMem a ∧
      (∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5 ∧ ev.target = none) := by
  have hvar0 := hvar
  obtain ⟨v, _, hv_eq, _, heo, hbd_e, hvw_e, hplaced, himgRead_eq, hrw, _⟩ := hvar
  obtain ⟨hwin, hba, himg_v, hpad⟩ := hplaced ▸ hadm.placed
  have himgRead : ∀ q, Within e.base.toNat 98 q → e.canRead q 1 = true := himgRead_eq ▸ hadm.imageRead
  have hbd : ScalarBoard e.sail := hbd_e ▸ hadm.board
  have hag : StateAgrees e.canRead e.sail e.cpu := hvw_e ▸ hadm.view
  have hmem : e.cpu.mem = refMem := funext hadm.memory
  have hpc : e.cpu.pc = e.base + 0#64 := by rw [hadm.pc, heo]
  have hx10 : e.cpu.reg 10#5 = addr a.store := by
    have h := hadm.argRegs 0 (by simp [argsList])
    simpa [argsList, addr] using h
  have hx11 : e.cpu.reg 11#5 = addr a.node := by
    have h := hadm.argRegs 1 (by simp [argsList])
    simpa [argsList, addr] using h
  have hread : ∀ q, spec.readable refMem a q → e.canRead q 1 = true := hadm.readPerm
  have hent0 := hent
  rcases hent with ⟨hstore_al, hstore_fit, hbo_al, hbo_ge, hfit_base, hnode_lt, _⟩
  have hbo_lt : blocksPartOffset refMem a < 2 ^ 64 := blocksPartOffset_lt refMem a
  have hnode64 : a.node < 2 ^ 64 := hadm.argFit a.node (by simp [argsList])
  have himg_s0 : ∀ i < 98, e.cpu.mem (e.base + BitVec.ofNat 64 i) = linkedByte a.preset i := by
    intro i hi; rw [← hv_eq]; exact himg_v i hi
  have himg : ∀ i < 98, e.cpu.mem (e.base + BitVec.ofNat 64 i) = linkedByte a.preset i := himg_s0
  -- 0x00: ld x16, 0x108(x10)
  have hbo_fit := fits_bo hstore_fit
  have hbo_al0 : (a.store + STORE_BLOCKS_OFFSET) % 8 = 0 := by unfold STORE_BLOCKS_OFFSET; omega
  have hbo_addr : e.cpu.reg 10#5 + BitVec.ofNat 64 (0x108#12 : BitVec 12).toNat =
      addr (a.store + STORE_BLOCKS_OFFSET) := by
    rw [hx10, show (0x108#12 : BitVec 12).toNat = STORE_BLOCKS_OFFSET from by decide, addr_add_always]
  have hbo_perm := canRead_store_field hread hstore_fit (off := STORE_BLOCKS_OFFSET)
    (by unfold STORE_BLOCKS_OFFSET STORE_FIXED CONFIG_SIZE; decide)
  obtain ⟨m1, hm1, hbd1, hag1⟩ := step_load8_imm a.preset e.sail e.cpu e.base 0 (by decide) (by decide)
    0x10853803#32 (lw_00 a.preset) (not_rvc_00 a.preset) 0x108#12 10#5 16#5 i00 rfl (dec_00 e.sail hbd)
    (by decide) _ hbo_fit hbo_al0 hbo_addr hag hbd hwin hba himg_s0 himgRead hpad hrw hpc hbo_perm
  obtain ⟨s1, hs1_step⟩ : ∃ s1, s1 = cpuStep e.cpu i00 := ⟨_, rfl⟩
  have hs1_eq : s1 = cpuPut (cpuAdvance e.cpu 4) 16#5 (read64Mem e.cpu.mem (e.cpu.reg 10#5 + 0x108#64)) := hs1_step.trans (cpuStep_00 e.cpu)
  have hag1 : StateAgrees e.canRead m1 s1 := by rw [hs1_eq]; exact hag1
  have hs1_mem : s1.mem = refMem := by rw [hs1_eq]; exact hmem
  have hs1_pc : s1.pc = e.base + 4#64 := by
    rw [hs1_eq, cpuPut, cpuAdvance, hpc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs1_x10 : s1.reg 10#5 = addr a.store := by rw [hs1_eq, cpuPut_reg_ne _ (by decide) (by decide)]; exact hx10
  have hs1_x11 : s1.reg 11#5 = addr a.node := by rw [hs1_eq, cpuPut_reg_ne _ (by decide) (by decide)]; exact hx11
  have hs1_x16 : s1.reg 16#5 = BitVec.ofNat 64 (blocksPartOffset refMem a) := by
    rw [hs1_eq, cpuPut_reg_eq _ (by decide)]
    have h108 : (0x108#64 : BitVec 64) = BitVec.ofNat 64 (0x108#12 : BitVec 12).toNat := by decide
    rw [h108, hbo_addr, hmem, addr]
    exact read64Mem_eq_ofNat_u64At refMem (a.store + STORE_BLOCKS_OFFSET) hbo_fit
  have hs1_sp : s1.reg 2#5 = e.cpu.reg 2#5 := by rw [hs1_eq, cpuPut_reg_ne _ (by decide) (by decide)]; rfl
  have hs1_ra : s1.reg 1#5 = e.cpu.reg 1#5 := by rw [hs1_eq, cpuPut_reg_ne _ (by decide) (by decide)]; rfl
  have hs1_pres : ∀ r ∈ lp64dPreservedRegs, s1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; rw [hs1_eq, cpuPut_reg_ne _ (lp64dPreserved_ne_0 hr) (lp64dPreserved_ne_16 hr)]; rfl
  have himg_s1 : ∀ i < 98, s1.mem (e.base + BitVec.ofNat 64 i) = linkedByte a.preset i := by
    intro i hi; rw [hs1_mem, ← hmem]; exact himg i hi
  -- 0x04: c.add x16, x10
  obtain ⟨m2, hm2, hbd2, hag2⟩ := step_cadd_reg a.preset m1 s1 e.base 4 (by decide) (by decide) (by decide)
    0x982a#16 (lh_04 a.preset) (by decide) 16#5 10#5 i04 rfl (dec_04 m1 hbd1) hag1 hbd1 hwin hba himg_s1 himgRead hpad hs1_pc
  obtain ⟨s2, hs2_step⟩ : ∃ s2, s2 = cpuStep s1 i04 := ⟨_, rfl⟩
  have hs2_eq : s2 = cpuPut (cpuAdvance s1 2) 16#5 (s1.reg 16#5 + s1.reg 10#5) := hs2_step.trans (cpuStep_04 s1)
  have hag2 : StateAgrees e.canRead m2 s2 := by rw [hs2_eq]; exact hag2
  have hs2_mem : s2.mem = refMem := by rw [hs2_eq]; exact hs1_mem
  have hs2_pc : s2.pc = e.base + 6#64 := by
    rw [hs2_eq, cpuPut, cpuAdvance, hs1_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs2_x10 : s2.reg 10#5 = addr a.store := by rw [hs2_eq, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs1_x10
  have hs2_x11 : s2.reg 11#5 = addr a.node := by rw [hs2_eq, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs1_x11
  have hs2_x16 : s2.reg 16#5 = addr (blocksBase refMem a) := by
    rw [hs2_eq, cpuPut_reg_eq _ (by decide), hs1_x16, hs1_x10, addr, ← BitVec.ofNat_add, Nat.add_comm]; rfl
  have hs2_sp : s2.reg 2#5 = e.cpu.reg 2#5 := by rw [hs2_eq, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs1_sp
  have hs2_ra : s2.reg 1#5 = e.cpu.reg 1#5 := by rw [hs2_eq, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs1_ra
  have hs2_pres : ∀ r ∈ lp64dPreservedRegs, s2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; rw [hs2_eq, cpuPut_reg_ne _ (lp64dPreserved_ne_0 hr) (lp64dPreserved_ne_16 hr)]; exact hs1_pres r hr
  have himg_s2 : ∀ i < 98, s2.mem (e.base + BitVec.ofNat 64 i) = linkedByte a.preset i := by
    intro i hi; rw [hs2_mem, ← hmem]; exact himg i hi
  -- 0x06: li x17, blockNodeSize
  obtain ⟨m3, hm3, hbd3, hag3⟩ := step_li_17 a.preset m2 s2 e.base 6 (by decide) (by decide)
    lw_06_main lw_06_min (not_rvc_06 a.preset) hag2 hbd2 hwin hba himg_s2 himgRead hpad hs2_pc
  obtain ⟨s3, hs3_step⟩ : ∃ s3, s3 = cpuStep s2 (i06 a.preset) := ⟨_, rfl⟩
  have hs3_eq : s3 = cpuPut (cpuAdvance s2 4) 17#5 ((BitVec.ofNat 12 (blockNodeSize a.preset)).signExtend 64) := hs3_step.trans (cpuStep_06 s2 a.preset)
  have hag3 : StateAgrees e.canRead m3 s3 := by rw [hs3_eq]; exact hag3
  have hs3_mem : s3.mem = refMem := by rw [hs3_eq]; exact hs2_mem
  have hs3_pc : s3.pc = e.base + 0x0a#64 := by
    rw [hs3_eq, cpuPut, cpuAdvance, hs2_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs3_x10 : s3.reg 10#5 = addr a.store := by rw [hs3_eq, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs2_x10
  have hs3_x11 : s3.reg 11#5 = addr a.node := by rw [hs3_eq, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs2_x11
  have hs3_x16 : s3.reg 16#5 = addr (blocksBase refMem a) := by rw [hs3_eq, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs2_x16
  have hs3_x17 : s3.reg 17#5 = BitVec.ofNat 64 (blockNodeSize a.preset) := by
    rw [hs3_eq, cpuPut_reg_eq _ (by decide)]
    cases a.preset <;> decide
  have hs3_sp : s3.reg 2#5 = e.cpu.reg 2#5 := by rw [hs3_eq, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs2_sp
  have hs3_ra : s3.reg 1#5 = e.cpu.reg 1#5 := by rw [hs3_eq, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs2_ra
  have hs3_pres : ∀ r ∈ lp64dPreservedRegs, s3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; rw [hs3_eq, cpuPut_reg_ne _ (lp64dPreserved_ne_0 hr) (lp64dPreserved_ne_17 hr)]; exact hs2_pres r hr
  have himg_s3 : ∀ i < 98, s3.mem (e.base + BitVec.ofNat 64 i) = linkedByte a.preset i := by
    intro i hi; rw [hs3_mem, ← hmem]; exact himg i hi
  -- 0x0a: mul x17, x11, x17
  obtain ⟨m4, hm4, hbd4, hag4⟩ := step_mul_low a.preset m3 s3 e.base 0x0a (by decide) (by decide)
    0x031588b3#32 (lw_0a a.preset) (not_rvc_0a a.preset) 11#5 i0a rfl (dec_0a m3 hbd3) hag3 hbd3 hwin hba himg_s3 himgRead hpad hs3_pc
  obtain ⟨s4, hs4_step⟩ : ∃ s4, s4 = cpuStep s3 i0a := ⟨_, rfl⟩
  have hs4_eq : s4 = cpuPut (cpuAdvance s3 4) 17#5 (BitVec.ofNat 64 (((s3.reg 11#5).toNat * (s3.reg 17#5).toNat) % 2 ^ 64)) := hs4_step.trans (cpuStep_0a s3)
  have hag4 : StateAgrees e.canRead m4 s4 := by rw [hs4_eq]; exact hag4
  have hnsz_lt : blockNodeSize a.preset < 2 ^ 64 := by cases a.preset <;> decide
  have hmul_lt : a.node * blockNodeSize a.preset < 2 ^ 64 := by
    have hle : a.node * blockNodeSize a.preset ≤ blocksCount refMem a * blockNodeSize a.preset :=
      Nat.mul_le_mul_right _ (by omega)
    have hbase_pos : 0 < blocksBase refMem a := by
      unfold blocksBase STORE_FIXED CONFIG_SIZE at *; omega
    unfold Fits at hfit_base; omega
  have hs4_mem : s4.mem = refMem := by rw [hs4_eq]; exact hs3_mem
  have hs4_pc : s4.pc = e.base + 0x0e#64 := by
    rw [hs4_eq, cpuPut, cpuAdvance, hs3_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs4_x10 : s4.reg 10#5 = addr a.store := by rw [hs4_eq, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs3_x10
  have hs4_x16 : s4.reg 16#5 = addr (blocksBase refMem a) := by rw [hs4_eq, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs3_x16
  have hs4_x17 : s4.reg 17#5 = BitVec.ofNat 64 (a.node * blockNodeSize a.preset) := by
    rw [hs4_eq, cpuPut_reg_eq _ (by decide), hs3_x11, hs3_x17, addr, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hnode64, Nat.mod_eq_of_lt hnsz_lt, Nat.mod_eq_of_lt hmul_lt]
  have hs4_sp : s4.reg 2#5 = e.cpu.reg 2#5 := by rw [hs4_eq, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs3_sp
  have hs4_ra : s4.reg 1#5 = e.cpu.reg 1#5 := by rw [hs4_eq, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs3_ra
  have hs4_pres : ∀ r ∈ lp64dPreservedRegs, s4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; rw [hs4_eq, cpuPut_reg_ne _ (lp64dPreserved_ne_0 hr) (lp64dPreserved_ne_17 hr)]; exact hs3_pres r hr
  have himg_s4 : ∀ i < 98, s4.mem (e.base + BitVec.ofNat 64 i) = linkedByte a.preset i := by
    intro i hi; rw [hs4_mem, ← hmem]; exact himg i hi
  -- 0x0e: add x12, x16, x17
  obtain ⟨m5, hm5, hbd5, hag5⟩ := step_add_12 a.preset m4 s4 e.base 0x0e (by decide) (by decide)
    (lw_0e a.preset) (not_rvc_0e a.preset) hag4 hbd4 hwin hba himg_s4 himgRead hpad hs4_pc
  obtain ⟨s5, hs5_step⟩ : ∃ s5, s5 = cpuStep s4 i0e := ⟨_, rfl⟩
  have hs5_eq : s5 = cpuPut (cpuAdvance s4 4) 12#5 (s4.reg 16#5 + s4.reg 17#5) := hs5_step.trans (cpuStep_0e s4)
  have hag5 : StateAgrees e.canRead m5 s5 := by rw [hs5_eq]; exact hag5
  have hs5_mem : s5.mem = refMem := by rw [hs5_eq]; exact hs4_mem
  have hs5_pc : s5.pc = e.base + 0x12#64 := by
    rw [hs5_eq, cpuPut, cpuAdvance, hs4_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs5_x10 : s5.reg 10#5 = addr a.store := by rw [hs5_eq, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs4_x10
  have hs5_x12 : s5.reg 12#5 = addr (blockNodeAddr a.preset refMem a a.node) := by
    rw [hs5_eq, cpuPut_reg_eq _ (by decide), hs4_x16, hs4_x17, addr, ← BitVec.ofNat_add]; rfl
  have hs5_sp : s5.reg 2#5 = e.cpu.reg 2#5 := by rw [hs5_eq, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs4_sp
  have hs5_ra : s5.reg 1#5 = e.cpu.reg 1#5 := by rw [hs5_eq, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs4_ra
  have hs5_pres : ∀ r ∈ lp64dPreservedRegs, s5.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; rw [hs5_eq, cpuPut_reg_ne _ (lp64dPreserved_ne_0 hr) (lp64dPreserved_ne_12 hr)]; exact hs4_pres r hr
  have himg_s5 : ∀ i < 98, s5.mem (e.base + BitVec.ofNat 64 i) = linkedByte a.preset i := by
    intro i hi; rw [hs5_mem, ← hmem]; exact himg i hi
  -- 0x12: ld x13, 0x118(x12)
  have hgl_sz : BLOCK_NODE_GAS_LIMIT + 8 ≤ blockNodeSize a.preset := by
    unfold BLOCK_NODE_GAS_LIMIT; cases a.preset <;> decide
  have hgl_fit := fits_node_field hfit_base hnode_lt hgl_sz
  have hgl_al : (blockNodeAddr a.preset refMem a a.node + BLOCK_NODE_GAS_LIMIT) % 8 = 0 := by
    have hm := blockNodeAddr_mod8 (p := a.preset) (m := refMem) (a := a) hstore_al hbo_al a.node
    unfold BLOCK_NODE_GAS_LIMIT; omega
  have hgl_addr : s5.reg 12#5 + BitVec.ofNat 64 (0x118#12 : BitVec 12).toNat =
      addr (blockNodeAddr a.preset refMem a a.node + BLOCK_NODE_GAS_LIMIT) := by
    rw [hs5_x12, show (0x118#12 : BitVec 12).toNat = BLOCK_NODE_GAS_LIMIT from by decide, addr_add_always]
  have hgl_perm := canRead_node_field hread hfit_base hnode_lt hgl_sz
  obtain ⟨m6, hm6, hbd6, hag6⟩ := step_load8_imm a.preset m5 s5 e.base 0x12 (by decide) (by decide)
    0x11863683#32 (lw_12 a.preset) (not_rvc_12 a.preset) 0x118#12 12#5 13#5 i12 rfl (dec_12 m5 hbd5)
    (by decide) _ hgl_fit hgl_al hgl_addr hag5 hbd5 hwin hba himg_s5 himgRead hpad hrw hs5_pc hgl_perm
  obtain ⟨s6, hs6_step⟩ : ∃ s6, s6 = cpuStep s5 i12 := ⟨_, rfl⟩
  have hs6_eq : s6 = cpuPut (cpuAdvance s5 4) 13#5 (read64Mem s5.mem (s5.reg 12#5 + 0x118#64)) := hs6_step.trans (cpuStep_12 s5)
  have hag6 : StateAgrees e.canRead m6 s6 := by rw [hs6_eq]; exact hag6
  have hs6_mem : s6.mem = refMem := by rw [hs6_eq]; exact hs5_mem
  have hs6_pc : s6.pc = e.base + 0x16#64 := by
    rw [hs6_eq, cpuPut, cpuAdvance, hs5_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs6_x10 : s6.reg 10#5 = addr a.store := by rw [hs6_eq, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs5_x10
  have hs6_x12 : s6.reg 12#5 = addr (blockNodeAddr a.preset refMem a a.node) := by
    rw [hs6_eq, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs5_x12
  have hbid_lt : nodeGasLimit a.preset refMem a a.node < 2 ^ 64 := nodeGasLimit_lt a.preset refMem a a.node
  have hs6_x13 : s6.reg 13#5 = BitVec.ofNat 64 (nodeGasLimit a.preset refMem a a.node) := by
    rw [hs6_eq, cpuPut_reg_eq _ (by decide)]
    have h118 : (0x118#64 : BitVec 64) = BitVec.ofNat 64 (0x118#12 : BitVec 12).toNat := by decide
    rw [h118, hgl_addr, hs5_mem, addr]
    exact read64Mem_eq_ofNat_u64At refMem (blockNodeAddr a.preset refMem a a.node + BLOCK_NODE_GAS_LIMIT) hgl_fit
  have hs6_sp : s6.reg 2#5 = e.cpu.reg 2#5 := by rw [hs6_eq, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs5_sp
  have hs6_ra : s6.reg 1#5 = e.cpu.reg 1#5 := by rw [hs6_eq, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs5_ra
  have hs6_pres : ∀ r ∈ lp64dPreservedRegs, s6.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; rw [hs6_eq, cpuPut_reg_ne _ (lp64dPreserved_ne_0 hr) (lp64dPreserved_ne_13 hr)]; exact hs5_pres r hr
  obtain ⟨mf, sf, evsLoop, hwLoop, hstLoop, hlimLoop, hmemLoop, hraLoop, hpresLoop,
    haccLoop, hlenLoop, hlowLoop⟩ :=
    eval_loop e refMem a ⟨hstore_al, hstore_fit, hbo_al, hent0.2.2.2.1, hfit_base, hnode_lt, hent0.2.2.2.2.2.2⟩
      hvar0 hadm a.node hnode_lt m6 s6 (nodeGasLimit a.preset refMem a a.node) hbid_lt hag6 hbd6
      hs6_mem hs6_pc hs6_x10 hs6_x12 hs6_x13 hs6_sp hs6_ra hs6_pres
  let evs6 : List Event :=
    [{ pc := e.cpu.pc, sp := e.cpu.reg 2#5, accesses := dataAccessesAt e.cpu i00, target := none },
     { pc := s1.pc, sp := s1.reg 2#5, accesses := dataAccessesAt s1 i04, target := none },
     { pc := s2.pc, sp := s2.reg 2#5, accesses := dataAccessesAt s2 (i06 a.preset), target := none },
     { pc := s3.pc, sp := s3.reg 2#5, accesses := dataAccessesAt s3 i0a, target := none },
     { pc := s4.pc, sp := s4.reg 2#5, accesses := dataAccessesAt s4 i0e, target := none },
     { pc := s5.pc, sp := s5.reg 2#5, accesses := dataAccessesAt s5 i12, target := none }]
  have hevs6_acc : evs6.flatMap Event.accesses =
      [⟨false, addr (a.store + STORE_BLOCKS_OFFSET), 8⟩,
       ⟨false, addr (blockNodeAddr a.preset refMem a a.node + BLOCK_NODE_GAS_LIMIT), 8⟩] := by
    simp only [evs6, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      dataAccessesAt, i06]
    rw [show (0x108#64 : BitVec 64) = BitVec.ofNat 64 (0x108#12 : BitVec 12).toNat from by decide, hbo_addr,
      show (0x118#64 : BitVec 64) = BitVec.ofNat 64 (0x118#12 : BitVec 12).toNat from by decide, hgl_addr]
    cases a.preset <;> rfl
  refine ⟨mf, sf, evs6 ++ evsLoop,
    .step rfl hm1 hs1_step hag1 (.step rfl hm2 hs2_step hag2 (.step rfl hm3 hs3_step hag3
      (.step rfl hm4 hs4_step hag4 (.step rfl hm5 hs5_step hag5 (.step rfl hm6 hs6_step hag6 hwLoop))))),
    ?_, ?_, hmemLoop, ⟨hraLoop, hpresLoop⟩, ?_, ?_, ?_⟩
  · unfold expectedResult; exact hstLoop
  · intro limit hlim; unfold expectedResult at hlim; exact hlimLoop limit hlim
  · rw [List.flatMap_append, hevs6_acc, haccLoop]; rfl
  · simp [evs6, hlenLoop, expectedSteps]; omega
  · intro ev hev
    rw [List.mem_append] at hev
    rcases hev with h6 | htl
    · simp only [evs6, List.mem_cons, List.not_mem_nil, or_false] at h6
      rcases h6 with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨rfl, rfl⟩
      · exact ⟨hs1_sp, rfl⟩
      · exact ⟨hs2_sp, rfl⟩
      · exact ⟨hs3_sp, rfl⟩
      · exact ⟨hs4_sp, rfl⟩
      · exact ⟨hs5_sp, rfl⟩
    · exact hlowLoop ev htl

/-! ## `equal`, `return_limit`, and `publicTrace` -/

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a ent ⟨⟨_hfix, hadm⟩, hvMatch⟩
  have hexec_prop : e.execRun = SailWalk e.canRead := by
    rcases hvMatch with ⟨_, _, _, _, _, _, _, _, _, _, h⟩; exact h
  obtain ⟨mf, sf, evs, hwalk, hstatus, _hlim, hf_mem, hret, hacc, hlen, hlow⟩ := eval_fn e m a ent hvMatch hadm
  have hall_w : ∀ acc ∈ evs.flatMap Event.accesses, acc.write = false := by
    intro acc hacc_m; rw [hacc] at hacc_m
    exact expectedAccesses_writes_false m a acc hacc_m
  have hwr : dataBytes e true evs = [] := dataBytes_true_nil_of_all e evs hall_w
  have hcalls : calls e evs = [] := calls_eq_nil_of_all e evs fun ev hev => (hlow ev hev).2
  have hstk : stackUse e evs = 0 := stackUse_eq_zero_of_sp e evs fun ev hev => (hlow ev hev).1
  have hent0 := ent
  have hguar : spec.Guarantees .riscv64 stepBound (machine.stack e) m a (project e sf evs) := by
    refine
      { result := ⟨fun p => by dsimp only [project]; rw [hf_mem],
          by
            dsimp only [project, expectedStatus]
            change (sf.reg 10#5).toNat = _
            rw [hstatus]
            generalize expectedResult m a = res
            cases res <;> rfl⟩
        writes := fun p hp => by dsimp only [project] at hp; rw [hwr] at hp; cases hp
        reads := fun p hp => by
          dsimp only [project] at hp
          rw [dataBytes_false_of_all e evs hall_w, hacc] at hp
          have hmem_raw : p ∈ (expectedAccesses m a).flatMap DataAccess.addresses :=
            (List.mem_filter.mp hp).1
          rcases ent with ⟨_, hstore_fit, _, _, hfit_base, hnode_lt, _⟩
          unfold expectedAccesses at hmem_raw
          rw [List.flatMap_append, List.flatMap_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hmem_raw
          simp only [List.mem_append] at hmem_raw
          rcases hmem_raw with (hin1 | hin2) | hin_loop
          · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hin1
            obtain ⟨j, hj, rfl⟩ := hin1
            refine Or.inl (Or.inl ?_)
            have hw := within_of_add hstore_fit (off := STORE_BLOCKS_OFFSET)
              (by unfold STORE_BLOCKS_OFFSET STORE_FIXED CONFIG_SIZE; decide) hj
            simpa [addr_add_always, Nat.add_assoc] using hw
          · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hin2
            obtain ⟨j, hj, rfl⟩ := hin2
            refine Or.inl (Or.inr ?_)
            have hsz : BLOCK_NODE_GAS_LIMIT + 8 ≤ blockNodeSize a.preset := by
              unfold BLOCK_NODE_GAS_LIMIT; cases a.preset <;> decide
            have hmul : (a.node + 1) * blockNodeSize a.preset ≤ blocksCount m a * blockNodeSize a.preset :=
              Nat.mul_le_mul_right _ (by omega)
            rw [Nat.succ_mul] at hmul
            have hw := within_of_add hfit_base (off := a.node * blockNodeSize a.preset + BLOCK_NODE_GAS_LIMIT)
              (by omega) hj
            simpa [blockNodeAddr, addr_add_always, Nat.add_assoc] using hw
          · rw [List.mem_flatMap] at hin_loop
            obtain ⟨acc, hacc_mem, hq⟩ := hin_loop
            exact Or.inl (loopAccesses_readable hent0 (a.node + 1) a.node hnode_lt acc hacc_mem p hq)
        unchanged := fun p _ _ _ => by dsimp only [project]; rw [hf_mem]
        rollback := fun _ p hp => False.elim hp
        noFailedEffects := fun _ => rfl
        calls := fun c hc => by dsimp only [project] at hc; rw [hcalls] at hc; cases hc
        effects := rfl
        stack := by dsimp only [project, spec, stackBytes]; rw [hstk]; exact Nat.le_refl _
        steps := by
          dsimp only [project]; rw [hlen]
          unfold expectedSteps stepBound
          have hle := loopSteps_le hent0 a.node hent0.2.2.2.2.2.1 (a.node + 1) (Nat.lt_succ_self _)
          omega }
  refine ⟨⟨⟨mf, sf⟩, project e sf evs, evs, ?_, rfl⟩, ?_⟩
  · change e.execRun e.sail e.cpu mf sf evs
    rw [hexec_prop]; exact hwalk
  · intro f' run' ⟨evs', hw', hproj⟩
    change e.execRun e.sail e.cpu f'.sail f'.cpu evs' at hw'
    rw [hexec_prop] at hw'
    obtain ⟨hm_eq, hs_eq, hevs_eq⟩ := SailWalk.unique hwalk hw'
    subst hm_eq hs_eq hevs_eq
    rw [hproj]
    exact ⟨hguar, hret⟩

theorem return_limit :
    ∀ e m a f r,
      spec.entry m a →
      machine.admissible e m a →
      machine.exec e f r →
      ∀ limit, expectedResult m a = .ok limit →
        f.cpu.reg 11#5 = BitVec.ofNat 64 limit := by
  intro e m a f r hent ⟨⟨_hfix, hadm⟩, hvMatch⟩ ⟨evs, hex, _⟩ limit hlim
  have hexec_prop : e.execRun = SailWalk e.canRead := by
    rcases hvMatch with ⟨_, _, _, _, _, _, _, _, _, _, h⟩; exact h
  change e.execRun e.sail e.cpu f.sail f.cpu evs at hex
  rw [hexec_prop] at hex
  obtain ⟨mf', sf', evs', hwalk', _, hlim', _, _, _, _, _⟩ := eval_fn e m a hent hvMatch hadm
  have huniq := SailWalk.unique hex hwalk'
  rcases huniq with ⟨_, hsf_eq, _⟩
  rw [hsf_eq]
  exact hlim' limit hlim

private def pubFilter (e : Env) (p : Lantern.Reference.Address) : Bool :=
  !decide (stack e p) && !decide (image e p)

private theorem readable_congr_params {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (hent1 : spec.entry m₁ a) (hagree : ∀ p, spec.readable m₁ a p → m₁ p = m₂ p) :
    blocksPartOffset m₁ a = blocksPartOffset m₂ a ∧ blocksCount m₁ a = blocksCount m₂ a := by
  have hstore_fit := hent1.2.1
  constructor
  · apply u64At_congr rfl
    intro j hj
    apply hagree; refine Or.inl ?_
    have hw := within_of_add hstore_fit (off := STORE_BLOCKS_OFFSET)
      (by unfold STORE_BLOCKS_OFFSET STORE_FIXED CONFIG_SIZE; decide) hj
    simpa [addr_add_always, Nat.add_assoc] using hw
  · apply u64At_congr rfl
    intro j hj
    apply hagree; refine Or.inl ?_
    have hw := within_of_add hstore_fit (off := STORE_BLOCKS_COUNT)
      (by unfold STORE_BLOCKS_COUNT STORE_FIXED CONFIG_SIZE; decide) hj
    simpa [addr_add_always, Nat.add_assoc] using hw

private theorem nodeFields_congr {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (hent1 : spec.entry m₁ a) (hagree : ∀ p, spec.readable m₁ a p → m₁ p = m₂ p)
    (hbo : blocksPartOffset m₁ a = blocksPartOffset m₂ a) {idx : Nat} (hidx : idx < blocksCount m₁ a) :
    blockNodeAddr a.preset m₁ a idx = blockNodeAddr a.preset m₂ a idx ∧
    nodeParent a.preset m₁ a idx = nodeParent a.preset m₂ a idx ∧
    nodeParentPayload a.preset m₁ a idx = nodeParentPayload a.preset m₂ a idx ∧
    nodePayloadVerified a.preset m₁ a idx = nodePayloadVerified a.preset m₂ a idx ∧
    nodeGasLimit a.preset m₁ a idx = nodeGasLimit a.preset m₂ a idx := by
  have hfit_base := hent1.2.2.2.2.1
  have hstride_le : (idx + 1) * blockNodeSize a.preset ≤ blocksCount m₁ a * blockNodeSize a.preset :=
    Nat.mul_le_mul_right _ (by omega)
  have haddr : blockNodeAddr a.preset m₁ a idx = blockNodeAddr a.preset m₂ a idx := by
    simp [blockNodeAddr, blocksBase, hbo]
  refine ⟨haddr, ?_, ?_, ?_, ?_⟩
  · apply u64At_congr (by rw [haddr])
    intro j hj; rw [← haddr]; apply hagree; refine Or.inr ?_
    have hsz : BLOCK_NODE_PARENT + 8 ≤ blockNodeSize a.preset := by
      unfold BLOCK_NODE_PARENT; cases a.preset <;> decide
    have hw := within_of_add hfit_base (off := idx * blockNodeSize a.preset + BLOCK_NODE_PARENT)
      (by rw [Nat.succ_mul] at hstride_le; omega) hj
    simpa [blockNodeAddr, addr_add_always, Nat.add_assoc] using hw
  · apply u64At_congr (by rw [haddr])
    intro j hj; rw [← haddr]; apply hagree; refine Or.inr ?_
    have hsz : BLOCK_NODE_PARENT_PAYLOAD + 8 ≤ blockNodeSize a.preset := by
      unfold BLOCK_NODE_PARENT_PAYLOAD; cases a.preset <;> decide
    have hw := within_of_add hfit_base (off := idx * blockNodeSize a.preset + BLOCK_NODE_PARENT_PAYLOAD)
      (by rw [Nat.succ_mul] at hstride_le; omega) hj
    simpa [blockNodeAddr, addr_add_always, Nat.add_assoc] using hw
  · apply u64At_congr (by rw [haddr])
    intro j hj; rw [← haddr]; apply hagree; refine Or.inr ?_
    have hsz : BLOCK_NODE_PAYLOAD_VERIFIED + 8 ≤ blockNodeSize a.preset := by
      unfold BLOCK_NODE_PAYLOAD_VERIFIED; cases a.preset <;> decide
    have hw := within_of_add hfit_base (off := idx * blockNodeSize a.preset + BLOCK_NODE_PAYLOAD_VERIFIED)
      (by rw [Nat.succ_mul] at hstride_le; omega) hj
    simpa [blockNodeAddr, addr_add_always, Nat.add_assoc] using hw
  · apply u64At_congr (by rw [haddr])
    intro j hj; rw [← haddr]; apply hagree; refine Or.inr ?_
    have hsz : BLOCK_NODE_GAS_LIMIT + 8 ≤ blockNodeSize a.preset := by
      unfold BLOCK_NODE_GAS_LIMIT; cases a.preset <;> decide
    have hw := within_of_add hfit_base (off := idx * blockNodeSize a.preset + BLOCK_NODE_GAS_LIMIT)
      (by rw [Nat.succ_mul] at hstride_le; omega) hj
    simpa [blockNodeAddr, addr_add_always, Nat.add_assoc] using hw

private theorem loop_congr (m₁ m₂ : Lantern.Reference.Memory) (a : Args)
    (hent1 : spec.entry m₁ a) (hagree : ∀ p, spec.readable m₁ a p → m₁ p = m₂ p)
    (hbo : blocksPartOffset m₁ a = blocksPartOffset m₂ a) :
    ∀ fuel cur, cur < blocksCount m₁ a →
      loopAccesses m₁ a fuel cur = loopAccesses m₂ a fuel cur ∧
      loopSteps m₁ a fuel cur = loopSteps m₂ a fuel cur
  | 0, _, _ => ⟨rfl, rfl⟩
  | fuel + 1, cur, hcur => by
    obtain ⟨haddr, hpar, hpp, _, _⟩ := nodeFields_congr hent1 hagree hbo hcur
    by_cases hpar_none : nodeParent a.preset m₁ a cur = NODE_NONE
    · have hpar_none2 : nodeParent a.preset m₂ a cur = NODE_NONE := by rw [← hpar]; exact hpar_none
      simp [loopAccesses, loopSteps, haddr, hpar_none, hpar_none2]
    · have hpar_lt : nodeParent a.preset m₁ a cur < cur := hent1.2.2.2.2.2.2 cur hcur hpar_none
      have hpar_cnt : nodeParent a.preset m₁ a cur < blocksCount m₁ a := Nat.lt_trans hpar_lt hcur
      obtain ⟨hpar_addr, _, _, hpar_ver, hpar_gl⟩ := nodeFields_congr hent1 hagree hbo hpar_cnt
      have hpar_none2 : nodeParent a.preset m₂ a cur ≠ NODE_NONE := by rw [← hpar]; exact hpar_none
      have ih := loop_congr m₁ m₂ a hent1 hagree hbo fuel (nodeParent a.preset m₁ a cur) hpar_cnt
      by_cases hpp_full : nodeParentPayload a.preset m₁ a cur = PAYLOAD_STATUS_FULL
      · have hpp_full2 : nodeParentPayload a.preset m₂ a cur = PAYLOAD_STATUS_FULL := by rw [← hpp]; exact hpp_full
        constructor
        · dsimp only [loopAccesses]
          simp only [hpar_none, hpar_none2, hpp_full, hpp_full2, ite_false, ite_true]
          rw [haddr, hpar_addr, hpar_ver, hpar]
        · dsimp only [loopSteps]
          simp only [hpar_none, hpar_none2, hpp_full, hpp_full2, ite_false, ite_true]
          rw [hpar_ver, hpar_gl, hpar]
      · have hpp_nfull2 : nodeParentPayload a.preset m₂ a cur ≠ PAYLOAD_STATUS_FULL := by rw [← hpp]; exact hpp_full
        constructor
        · dsimp only [loopAccesses]
          simp only [hpar_none, hpar_none2, hpp_full, hpp_nfull2, ite_false]
          rw [haddr, ih.1, hpar]
        · dsimp only [loopSteps]
          simp only [hpar_none, hpar_none2, hpp_full, hpp_nfull2, ite_false]
          rw [ih.2, hpar]

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2 ⟨⟨_, hadm1⟩, hvar1⟩ ⟨⟨_, hadm2⟩, hvar2⟩
    hsame hpub hex1 hex2
  change Env at e₁ e₂
  obtain ⟨hbase_eq, htb_eq, _, hsb_eq, _, _, hsp_eq, _⟩ := hsame
  have hfilt_eq : pubFilter e₁ = pubFilter e₂ := by
    funext p
    have hsp_eq' : e₁.cpu.reg 2#5 = e₂.cpu.reg 2#5 := hsp_eq
    have hstk : decide (stack e₁ p) = decide (stack e₂ p) :=
      decide_eq_decide.mpr (by simp [stack, hsp_eq', hsb_eq])
    have himg : decide (image e₁ p) = decide (image e₂ p) :=
      decide_eq_decide.mpr (by simp [image, hbase_eq, htb_eq])
    rw [pubFilter, pubFilter, hstk, himg]
  have hcan1 : e₁.execRun = SailWalk e₁.canRead := by
    rcases hvar1 with ⟨_, _, _, _, _, _, _, _, _, _, h⟩; exact h
  have hcan2 : e₂.execRun = SailWalk e₂.canRead := by
    rcases hvar2 with ⟨_, _, _, _, _, _, _, _, _, _, h⟩; exact h
  rcases hex1 with ⟨evs₁, hsw₁, hr₁⟩
  rcases hex2 with ⟨evs₂, hsw₂, hr₂⟩
  change e₁.execRun e₁.sail e₁.cpu f₁.sail f₁.cpu evs₁ at hsw₁
  change e₂.execRun e₂.sail e₂.cpu f₂.sail f₂.cpu evs₂ at hsw₂
  rw [hcan1] at hsw₁
  rw [hcan2] at hsw₂
  obtain ⟨mf1, sf1, evs1', hsw1', _, _, _, _, hacc1, hlen1, hlow1⟩ := eval_fn e₁ m₁ a hent1 hvar1 hadm1
  obtain ⟨mf2, sf2, evs2', hsw2', _, _, _, _, hacc2, hlen2, hlow2⟩ := eval_fn e₂ m₂ a hent2 hvar2 hadm2
  have hcu1 := SailWalk.unique hsw₁ hsw1'
  have hcu2 := SailWalk.unique hsw₂ hsw2'
  have hagree : ∀ p, spec.readable m₁ a p → m₁ p = m₂ p := fun p hp => hpub p hp id
  obtain ⟨hbo, _⟩ := readable_congr_params hent1 hagree
  obtain ⟨hnode_addr, _, _, _, _⟩ := nodeFields_congr hent1 hagree hbo hent1.2.2.2.2.2.1
  obtain ⟨hla, hls⟩ := loop_congr m₁ m₂ a hent1 hagree hbo (a.node + 1) a.node hent1.2.2.2.2.2.1
  have hall1 : ∀ acc ∈ evs₁.flatMap Event.accesses, acc.write = false := by
    intro acc ha; rw [hcu1.2.2, hacc1] at ha; exact expectedAccesses_writes_false m₁ a acc ha
  have hall2 : ∀ acc ∈ evs₂.flatMap Event.accesses, acc.write = false := by
    intro acc ha; rw [hcu2.2.2, hacc2] at ha; exact expectedAccesses_writes_false m₂ a acc ha
  have hc1 : calls e₁ evs₁ = [] := by
    rw [hcu1.2.2]; exact calls_eq_nil_of_all e₁ evs1' (fun ev hev => (hlow1 ev hev).2)
  have hc2 : calls e₂ evs₂ = [] := by
    rw [hcu2.2.2]; exact calls_eq_nil_of_all e₂ evs2' (fun ev hev => (hlow2 ev hev).2)
  have hw1 : dataBytes e₁ true evs₁ = [] := dataBytes_true_nil_of_all e₁ evs₁ hall1
  have hw2 : dataBytes e₂ true evs₂ = [] := dataBytes_true_nil_of_all e₂ evs₂ hall2
  have hreads1 : dataBytes e₁ false evs₁ =
      ((expectedAccesses m₁ a).flatMap DataAccess.addresses).filter (pubFilter e₁) := by
    rw [dataBytes_false_of_all e₁ evs₁ hall1, hcu1.2.2, hacc1]; rfl
  have hreads2 : dataBytes e₂ false evs₂ =
      ((expectedAccesses m₂ a).flatMap DataAccess.addresses).filter (pubFilter e₂) := by
    rw [dataBytes_false_of_all e₂ evs₂ hall2, hcu2.2.2, hacc2]; rfl
  have hexp_acc : expectedAccesses m₁ a = expectedAccesses m₂ a := by
    simp only [expectedAccesses, hnode_addr, hla]
  have hexp_steps : expectedSteps m₁ a = expectedSteps m₂ a := by
    simp only [expectedSteps, hls]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hr₁, hr₂]; dsimp only [project]; rw [hreads1, hreads2, hexp_acc, hfilt_eq]
  · rw [hr₁, hr₂]; dsimp only [project]; rw [hw1, hw2]
  · rw [hr₁, hr₂]; dsimp only [project]; rw [hc1, hc2]
  · rw [hr₁, hr₂]; dsimp only [project]
  · rw [hr₁, hr₂]; dsimp only [project]; rw [hcu1.2.2, hcu2.2.2, hlen1, hlen2, hexp_steps]

/-! ## Non-Vacuity Witness -/

private def nvBase : Addr := 0x80001000#64
private def nvStore : Nat := 0x80002000
private def nvSp : Addr := 0x80008000#64
private def nvRa : Addr := 0x80001056#64

private def nvArgs : Args :=
  { preset := .mainnet, store := nvStore, node := 0 }

private def nvMem0 : Lantern.Reference.Memory := fun p =>
  let q := p.toNat
  if 0x80001000 ≤ q ∧ q < 0x80001062 then linkedByte .mainnet (q - 0x80001000)
  else 0#8

private def nvMem1 : Lantern.Reference.Memory :=
  store64Mem nvMem0 (addr (nvStore + STORE_BLOCKS_OFFSET)) (BitVec.ofNat 64 STORE_FIXED)

private def nvMem2 : Lantern.Reference.Memory :=
  store64Mem nvMem1 (addr (nvStore + STORE_BLOCKS_COUNT)) 1#64

private def nvMem3 : Lantern.Reference.Memory :=
  store64Mem nvMem2 (addr (nvStore + STORE_FIXED + BLOCK_NODE_ROOT)) 1#64

private def nvMem4 : Lantern.Reference.Memory :=
  store64Mem nvMem3 (addr (nvStore + STORE_FIXED + BLOCK_NODE_PARENT)) 0xffffffffffffffff#64

private def nvMem : Lantern.Reference.Memory :=
  store64Mem nvMem4 (addr (nvStore + STORE_FIXED + BLOCK_NODE_GAS_LIMIT)) 42#64

private def nvCanRead (p : Addr) (n : Nat) : Bool :=
  (List.range n).all fun i =>
    let q := (p + BitVec.ofNat 64 i).toNat
    (0x80001000 ≤ q && q < 0x80001064) ||
    (0x80002000 ≤ q && q < 0x80002000 + STORE_FIXED + blockNodeSize .mainnet)

private def nvCpu : CPU :=
  { pc := nvBase
    regs := fun r =>
      if r = 10#5 then addr nvArgs.store
      else if r = 11#5 then addr nvArgs.node
      else if r = 2#5 then nvSp
      else if r = 1#5 then nvRa
      else 0#64
    mem := nvMem }

private theorem pairwise_range_map (base len : Nat) :
    ((List.range len).map (base + ·)).Pairwise (fun x y => (x == y) = false) := by
  rw [List.pairwise_map]
  refine List.Pairwise.imp (fun {a b} hab => by simp; omega) List.pairwise_lt_range

private def nvAddrs : List Nat :=
  (List.range 100).map (0x80001000 + ·) ++
  (List.range (STORE_FIXED + blockNodeSize .mainnet)).map (0x80002000 + ·)

private def nvMemMap : Std.ExtHashMap Nat (BitVec 8) :=
  Std.ExtHashMap.ofList (nvAddrs.map fun q => (q, nvMem (BitVec.ofNat 64 q)))

private def nvSail : SailMachine := scalarStateInit nvCpu.pc nvCpu.reg nvMemMap

private theorem nvBo : blocksPartOffset nvMem nvArgs = STORE_FIXED := by
  have hu : ∀ j < 8,
      nvMem (addr (nvStore + STORE_BLOCKS_OFFSET + j)) =
      nvMem1 (addr (nvStore + STORE_BLOCKS_OFFSET + j)) := by
    intro j hj
    have hsum : nvStore + STORE_BLOCKS_OFFSET + j < 2 ^ 64 := by
      unfold STORE_BLOCKS_OFFSET nvStore; omega
    have h5 : ¬Within (nvStore + STORE_FIXED + BLOCK_NODE_GAS_LIMIT) 8 (addr (nvStore + STORE_BLOCKS_OFFSET + j)) := by
      unfold Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsum]
      unfold STORE_FIXED CONFIG_SIZE BLOCK_NODE_GAS_LIMIT STORE_BLOCKS_OFFSET nvStore; omega
    have h4 : ¬Within (nvStore + STORE_FIXED + BLOCK_NODE_PARENT) 8 (addr (nvStore + STORE_BLOCKS_OFFSET + j)) := by
      unfold Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsum]
      unfold STORE_FIXED CONFIG_SIZE BLOCK_NODE_PARENT STORE_BLOCKS_OFFSET nvStore; omega
    have h3 : ¬Within (nvStore + STORE_FIXED + BLOCK_NODE_ROOT) 8 (addr (nvStore + STORE_BLOCKS_OFFSET + j)) := by
      unfold Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsum]
      unfold STORE_FIXED CONFIG_SIZE BLOCK_NODE_ROOT STORE_BLOCKS_OFFSET nvStore; omega
    have h2 : ¬Within (nvStore + STORE_BLOCKS_COUNT) 8 (addr (nvStore + STORE_BLOCKS_OFFSET + j)) := by
      unfold Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsum]
      unfold STORE_BLOCKS_COUNT STORE_BLOCKS_OFFSET nvStore; omega
    unfold nvMem nvMem4 nvMem3 nvMem2
    rw [store64Mem_outside _ _ _ (by unfold Fits STORE_FIXED CONFIG_SIZE BLOCK_NODE_GAS_LIMIT nvStore; decide) _ h5,
        store64Mem_outside _ _ _ (by unfold Fits STORE_FIXED CONFIG_SIZE BLOCK_NODE_PARENT nvStore; decide) _ h4,
        store64Mem_outside _ _ _ (by unfold Fits STORE_FIXED CONFIG_SIZE BLOCK_NODE_ROOT nvStore; decide) _ h3,
        store64Mem_outside _ _ _ (by unfold Fits STORE_BLOCKS_COUNT nvStore; decide) _ h2]
  have heq : u64At nvMem (nvStore + STORE_BLOCKS_OFFSET) = u64At nvMem1 (nvStore + STORE_BLOCKS_OFFSET) :=
    u64At_congr rfl hu
  unfold blocksPartOffset nvArgs
  change u64At nvMem (nvStore + STORE_BLOCKS_OFFSET) = STORE_FIXED
  rw [heq]
  unfold nvMem1
  rw [u64At_store64Mem nvMem0 (nvStore + STORE_BLOCKS_OFFSET) (BitVec.ofNat 64 STORE_FIXED)
    (by unfold Fits STORE_BLOCKS_OFFSET nvStore; decide)]
  unfold STORE_FIXED CONFIG_SIZE; decide

private theorem nvBc : blocksCount nvMem nvArgs = 1 := by
  have hu : ∀ j < 8,
      nvMem (addr (nvStore + STORE_BLOCKS_COUNT + j)) =
      nvMem2 (addr (nvStore + STORE_BLOCKS_COUNT + j)) := by
    intro j hj
    have hsum : nvStore + STORE_BLOCKS_COUNT + j < 2 ^ 64 := by
      unfold STORE_BLOCKS_COUNT nvStore; omega
    have h5 : ¬Within (nvStore + STORE_FIXED + BLOCK_NODE_GAS_LIMIT) 8 (addr (nvStore + STORE_BLOCKS_COUNT + j)) := by
      unfold Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsum]
      unfold STORE_FIXED CONFIG_SIZE BLOCK_NODE_GAS_LIMIT STORE_BLOCKS_COUNT nvStore; omega
    have h4 : ¬Within (nvStore + STORE_FIXED + BLOCK_NODE_PARENT) 8 (addr (nvStore + STORE_BLOCKS_COUNT + j)) := by
      unfold Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsum]
      unfold STORE_FIXED CONFIG_SIZE BLOCK_NODE_PARENT STORE_BLOCKS_COUNT nvStore; omega
    have h3 : ¬Within (nvStore + STORE_FIXED + BLOCK_NODE_ROOT) 8 (addr (nvStore + STORE_BLOCKS_COUNT + j)) := by
      unfold Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsum]
      unfold STORE_FIXED CONFIG_SIZE BLOCK_NODE_ROOT STORE_BLOCKS_COUNT nvStore; omega
    unfold nvMem nvMem4 nvMem3
    rw [store64Mem_outside _ _ _ (by unfold Fits STORE_FIXED CONFIG_SIZE BLOCK_NODE_GAS_LIMIT nvStore; decide) _ h5,
        store64Mem_outside _ _ _ (by unfold Fits STORE_FIXED CONFIG_SIZE BLOCK_NODE_PARENT nvStore; decide) _ h4,
        store64Mem_outside _ _ _ (by unfold Fits STORE_FIXED CONFIG_SIZE BLOCK_NODE_ROOT nvStore; decide) _ h3]
  have heq : u64At nvMem (nvStore + STORE_BLOCKS_COUNT) = u64At nvMem2 (nvStore + STORE_BLOCKS_COUNT) :=
    u64At_congr rfl hu
  unfold blocksCount nvArgs
  change u64At nvMem (nvStore + STORE_BLOCKS_COUNT) = 1
  rw [heq]
  unfold nvMem2
  rw [u64At_store64Mem nvMem1 (nvStore + STORE_BLOCKS_COUNT) 1#64
    (by unfold Fits STORE_BLOCKS_COUNT nvStore; decide)]
  rfl

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  have hboard : ScalarBoard nvSail := scalarStateInit_board nvCpu.pc nvCpu.reg nvMemMap
  have hregs : RegistersAgree nvSail nvCpu := scalarStateInit_regsAgree nvCpu nvMemMap
  have hnodup : nvAddrs.Pairwise (fun x y => (x == y) = false) := by
    dsimp only [nvAddrs]
    rw [List.pairwise_append]
    refine ⟨pairwise_range_map 0x80001000 100,
      pairwise_range_map 0x80002000 (STORE_FIXED + blockNodeSize .mainnet), fun x hx y hy => ?_⟩
    simp only [List.mem_map, List.mem_range] at hx hy
    rcases hx with ⟨i, hi, rfl⟩; rcases hy with ⟨j, hj, rfl⟩
    simp; omega
  have hram : RAMAgrees nvCanRead nvCpu.mem nvSail := by
    intro p hp
    have hp' : (0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001064) ∨
               (0x80002000 ≤ p.toNat ∧ p.toNat < 0x80002000 + STORE_FIXED + blockNodeSize .mainnet) := by
      simpa [nvCanRead, BitVec.add_zero, Nat.mod_eq_of_lt p.isLt] using hp
    have hmem_in : p.toNat ∈ nvAddrs := by
      simp only [nvAddrs, List.mem_append, List.mem_map, List.mem_range]
      rcases hp' with h | h
      · left; exact ⟨p.toNat - 0x80001000, by omega, by omega⟩
      · right; exact ⟨p.toNat - 0x80002000, by omega, by omega⟩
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
      textBytes := 98
      entryOffset := 0
      bound := 0
      calleeName := fun _ => ""
      view := StateAgrees nvCanRead nvSail nvCpu
      board := ScalarBoard nvSail
      placed := RAMWindow nvBase 100 ∧ nvBase.toNat % 4 = 0 ∧
        (∀ i < 98, nvCpu.mem (nvBase + BitVec.ofNat 64 i) = linkedByte .mainnet i) ∧
        nvCanRead (nvBase + 98#64) 1 = true ∧ nvCanRead (nvBase + 99#64) 1 = true
      imageRead := ∀ q, Within nvBase.toNat 98 q → nvCanRead q 1 = true
      canRead := nvCanRead
      canWrite := fun _ _ => false
      execRun := SailWalk nvCanRead }
  have hplaced : e.placed := by
    refine ⟨by decide, by decide, ?_, by decide, by decide⟩
    intro i hi
    have hnat : (nvBase + BitVec.ofNat 64 i).toNat = 0x80001000 + i := by
      change (0x80001000#64 + BitVec.ofNat 64 i).toNat = 0x80001000 + i
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      simp [Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 0x80001000 + i < 2 ^ 64)]
    have h5 : ¬Within (nvStore + STORE_FIXED + BLOCK_NODE_GAS_LIMIT) 8 (nvBase + BitVec.ofNat 64 i) := by
      unfold Within; rw [hnat]; unfold STORE_FIXED CONFIG_SIZE BLOCK_NODE_GAS_LIMIT nvStore; omega
    have h4 : ¬Within (nvStore + STORE_FIXED + BLOCK_NODE_PARENT) 8 (nvBase + BitVec.ofNat 64 i) := by
      unfold Within; rw [hnat]; unfold STORE_FIXED CONFIG_SIZE BLOCK_NODE_PARENT nvStore; omega
    have h3 : ¬Within (nvStore + STORE_FIXED + BLOCK_NODE_ROOT) 8 (nvBase + BitVec.ofNat 64 i) := by
      unfold Within; rw [hnat]; unfold STORE_FIXED CONFIG_SIZE BLOCK_NODE_ROOT nvStore; omega
    have h2 : ¬Within (nvStore + STORE_BLOCKS_COUNT) 8 (nvBase + BitVec.ofNat 64 i) := by
      unfold Within; rw [hnat]; unfold STORE_BLOCKS_COUNT nvStore; omega
    have h1 : ¬Within (nvStore + STORE_BLOCKS_OFFSET) 8 (nvBase + BitVec.ofNat 64 i) := by
      unfold Within; rw [hnat]; unfold STORE_BLOCKS_OFFSET nvStore; omega
    change nvMem (nvBase + BitVec.ofNat 64 i) = linkedByte .mainnet i
    unfold nvMem nvMem4 nvMem3 nvMem2 nvMem1
    rw [store64Mem_outside _ _ _ (by unfold Fits STORE_FIXED CONFIG_SIZE BLOCK_NODE_GAS_LIMIT nvStore; decide) _ h5,
        store64Mem_outside _ _ _ (by unfold Fits STORE_FIXED CONFIG_SIZE BLOCK_NODE_PARENT nvStore; decide) _ h4,
        store64Mem_outside _ _ _ (by unfold Fits STORE_FIXED CONFIG_SIZE BLOCK_NODE_ROOT nvStore; decide) _ h3,
        store64Mem_outside _ _ _ (by unfold Fits STORE_BLOCKS_COUNT nvStore; decide) _ h2,
        store64Mem_outside _ _ _ (by unfold Fits STORE_BLOCKS_OFFSET nvStore; decide) _ h1]
    have hin1 : 0x80001000 ≤ 0x80001000 + i := by omega
    have hin2 : 0x80001000 + i < 0x80001062 := by omega
    simp only [nvMem0, hnat, hin1, hin2, and_self, ↓reduceIte, Nat.add_sub_cancel_left]
  have hv : ⟨none, .mainnet, some .gloas, 0⟩ ∈ variants := by simp [variants]
  have hImg : HasImage e .mainnet :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun p hp => by
      have hp' : (0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001064) ∨
                 (0x80002000 ≤ p.toNat ∧ p.toNat < 0x80002000 + STORE_FIXED + blockNodeSize .mainnet) := by
        simpa [e, nvCanRead, BitVec.add_zero, Nat.mod_eq_of_lt p.isLt] using hp
      rcases hp' with h | h
      · exact ⟨by omega, by omega⟩
      · unfold STORE_FIXED CONFIG_SIZE at h; dsimp [blockNodeSize] at h; exact ⟨by omega, by omega⟩, rfl⟩
  have hvm : VariantMatch e nvArgs.preset := ⟨_, hv, rfl, hImg⟩
  have hbo' : blocksPartOffset nvMem nvArgs = STORE_FIXED := nvBo
  have hbc' : blocksCount nvMem nvArgs = 1 := nvBc
  have hent : spec.entry nvMem nvArgs := by
    refine ⟨by unfold nvArgs nvStore; decide,
      by unfold Fits STORE_FIXED CONFIG_SIZE nvArgs nvStore; decide,
      ?_, ?_, ?_, ?_, ?_⟩
    · change blocksPartOffset nvMem nvArgs % 8 = 0
      rw [hbo']; unfold STORE_FIXED CONFIG_SIZE; decide
    · change STORE_FIXED ≤ blocksPartOffset nvMem nvArgs
      rw [hbo']; exact Nat.le_refl _
    · change Fits (nvArgs.store + blocksPartOffset nvMem nvArgs) (blocksCount nvMem nvArgs * blockNodeSize .mainnet)
      rw [hbo', hbc']
      unfold Fits STORE_FIXED CONFIG_SIZE nvArgs nvStore; dsimp [blockNodeSize]; decide
    · change nvArgs.node < blocksCount nvMem nvArgs
      rw [hbc']; unfold nvArgs; decide
    · intro i hi hne
      have hi' : i < blocksCount nvMem nvArgs := hi
      rw [hbc'] at hi'
      have hi0 : i = 0 := by omega
      subst hi0
      exfalso; apply hne
      have hu : ∀ j < 8,
          nvMem (addr (nvStore + STORE_FIXED + BLOCK_NODE_PARENT + j)) =
          nvMem4 (addr (nvStore + STORE_FIXED + BLOCK_NODE_PARENT + j)) := by
        intro j hj
        have hsum : nvStore + STORE_FIXED + BLOCK_NODE_PARENT + j < 2 ^ 64 := by
          unfold STORE_FIXED CONFIG_SIZE BLOCK_NODE_PARENT nvStore; omega
        have h5 : ¬Within (nvStore + STORE_FIXED + BLOCK_NODE_GAS_LIMIT) 8
            (addr (nvStore + STORE_FIXED + BLOCK_NODE_PARENT + j)) := by
          unfold Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsum]
          unfold STORE_FIXED CONFIG_SIZE BLOCK_NODE_GAS_LIMIT BLOCK_NODE_PARENT nvStore; omega
        unfold nvMem
        exact store64Mem_outside _ _ _
          (by unfold Fits STORE_FIXED CONFIG_SIZE BLOCK_NODE_GAS_LIMIT nvStore; decide) _ h5
      change nodeParent .mainnet nvMem nvArgs 0 = NODE_NONE
      have hbo_val : blocksPartOffset nvMem nvArgs = STORE_FIXED := hbo'
      unfold nodeParent blockNodeAddr blocksBase
      dsimp only [nvArgs] at hbo_val ⊢
      rw [hbo_val, Nat.zero_mul, Nat.add_zero]
      rw [u64At_congr rfl hu]
      unfold nvMem4
      rw [u64At_store64Mem _ _ _ (by unfold Fits STORE_FIXED CONFIG_SIZE BLOCK_NODE_PARENT nvStore; decide)]
      unfold NODE_NONE; decide
  refine ⟨e, nvMem, nvArgs, hent, ⟨⟨_, hv, hImg⟩, ?_⟩, hvm⟩
  refine
    { board := hboard
      view := ⟨hregs, hram⟩
      placed := hplaced
      imageRead := fun p hp => by
        simp only [Within, nvBase] at hp
        have hp1 : 0x80001000 ≤ p.toNat := by
          rw [show (0x80001000#64).toNat = 0x80001000 from rfl] at hp; omega
        have hp2 : p.toNat < 0x80001064 := by
          rw [show (0x80001000#64).toNat = 0x80001000 from rfl] at hp; omega
        simp [nvCanRead, Nat.mod_eq_of_lt p.isLt, hp1, hp2]
      memory := fun _ => rfl
      pc := rfl
      argCount := by decide
      argRegs := fun i hi => by
        match i with
        | 0 => rfl
        | 1 => rfl
        | n + 2 =>
          have hlen : (argsList nvArgs).length = 2 := rfl
          rw [hlen] at hi; omega
      argFit := fun x hx => by
        have hx' : x = 0x80002000 ∨ x = 0 := by
          change x ∈ [0x80002000, 0] at hx
          simpa using hx
        rcases hx' with rfl | rfl <;> decide
      spAligned := by simp [e, nvCpu, CPU.reg, nvSp]
      stackBound := rfl
      stackRAM := by dsimp only [spec, GetMaxPayloadGasLimit.spec, stackBytes]; simp [e, nvCpu, CPU.reg, nvSp]
      raEven := by simp [e, nvCpu, CPU.reg, nvRa]
      stackApart := fun p hp => by simp [Contract.stack, e, nvCpu] at hp; omega
      dataApart := fun p hp => False.elim hp
      stackPerm := fun p hp => by simp [Contract.stack, e, nvCpu] at hp; omega
      readPerm := fun p hp => by
        have hp_range : nvStore ≤ p.toNat ∧ p.toNat < nvStore + STORE_FIXED + blockNodeSize .mainnet := by
          rcases hp with h1 | h2
          · change Within nvStore STORE_FIXED p at h1
            unfold Within at h1; unfold nvStore STORE_FIXED CONFIG_SIZE at h1 ⊢
            dsimp only [blockNodeSize]; omega
          · change Within (nvArgs.store + blocksPartOffset nvMem nvArgs)
              (blocksCount nvMem nvArgs * blockNodeSize .mainnet) p at h2
            rw [hbo', hbc'] at h2
            unfold Within at h2; unfold nvArgs at h2
            unfold nvStore STORE_FIXED CONFIG_SIZE at h2 ⊢
            dsimp only [blockNodeSize] at h2 ⊢; omega
        have hp1 : 0x80002000 ≤ p.toNat := hp_range.1
        have hp2 : p.toNat < 0x80002000 + STORE_FIXED + blockNodeSize .mainnet := hp_range.2
        change nvCanRead p 1 = true
        simp [nvCanRead, Nat.mod_eq_of_lt p.isLt, hp1, hp2]
      writePerm := fun _ hp => False.elim hp }

end Lantern.RISCV64.lantern_get_max_payload_gas_limit

end

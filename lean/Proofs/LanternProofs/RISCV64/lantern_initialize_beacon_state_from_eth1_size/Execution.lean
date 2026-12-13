import LanternProofs.GenesisSize.Arithmetic
import LanternModels.RISCV64.lantern_initialize_beacon_state_from_eth1_sizeImage
import LanternProofs.RISCV64.SailDataHelpers

namespace Lantern.Proofs.RISCV64.lantern_initialize_beacon_state_from_eth1_size

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Models.RISCV64.lantern_initialize_beacon_state_from_eth1_size
open Lantern.Reference Lantern.Reference.GenesisSize
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def objectBytes : Preset → ByteArray
  | .mainnet => bytes0
  | .minimal => bytes1

def bodySize : Preset → Nat
  | .mainnet => 202
  | .minimal => 200

theorem objectSize (p : Preset) : (objectBytes p).size = bodySize p := by
  cases p <;> decide

def bodyOffset (p : Preset) (off : Nat) : Nat :=
  match p with
  | .mainnet => off
  | .minimal => off - 2

def guards (p : Preset) : List Nat :=
  [46, 58, 70, 88, 100, 118, 130, 148, 160].map (bodyOffset p)

def overflowOffset (p : Preset) : Nat := bodyOffset p 174
def jumpOffset (p : Preset) : Nat := bodyOffset p 172

theorem relocationTargets :
    relocations0 = ((guards .mainnet).map fun off => ⟨off, ".local+0xae", "R_RISCV_BRANCH"⟩) ++
      [⟨jumpOffset .mainnet, ".local+0xb0", "R_RISCV_RVC_JUMP"⟩] ∧
    relocations1 = ((guards .minimal).map fun off => ⟨off, ".local+0xac", "R_RISCV_BRANCH"⟩) ++
      [⟨jumpOffset .minimal, ".local+0xae", "R_RISCV_RVC_JUMP"⟩] := by decide

/-- Resolve the assembler's nine positive local B-immediates and the C.J displacement of four. -/
def linkedByte (p : Preset) (i : Nat) : BitVec 8 :=
  let raw := if h : i < (objectBytes p).size then (objectBytes p)[i].toBitVec else 0
  if i = jumpOffset p then raw ||| 0x10 else
  match (guards p).find? (fun off => off ≤ i && i < off + 4) with
  | none => raw
  | some off =>
    let d := overflowOffset p - off
    match i - off with
    | 0 => raw ||| BitVec.ofNat 8 (((d / 2048) % 2) * 128)
    | 1 => raw ||| BitVec.ofNat 8 ((d / 2) % 16)
    | 3 => raw ||| BitVec.ofNat 8 (((d / 32) % 64) * 2 + ((d / 4096) % 2) * 128)
    | _ => raw

abbrev addi (rd rs : Reg) (imm : BitVec 12) : instruction :=
  .Make_instruction_I (.ITYPE (imm, .Regidx rs, .Regidx rd, .ADDI))
abbrev alu (rd rs1 rs2 : Reg) (op : rop) : instruction :=
  .Make_instruction_R (.RTYPE (.Regidx rs2, .Regidx rs1, .Regidx rd, op))
abbrev branch (r1 r2 : Reg) (imm : BitVec 13) (op : bop) : instruction :=
  .Make_instruction_B (.BTYPE (imm, .Regidx r2, .Regidx r1, op))
abbrev load64 (rd base : Reg) (disp : BitVec 12) : instruction :=
  .Make_instruction_L (.LOAD (disp, .Regidx base, .Regidx rd, false, 8))
abbrev storeSize : instruction := .Make_instruction_S (.STORE (0, .Regidx 22, .Regidx 19, 8))
abbrev mulLow : mul_op := { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed }
abbrev mulHigh : mul_op := { result_part := .High, signed_rs1 := .Unsigned, signed_rs2 := .Unsigned }
abbrev multiply (rd : Reg) (op : mul_op) : instruction :=
  .Make_instruction_M (.MUL (.Regidx 7, .Regidx 6, .Regidx rd, op))
abbrev cMove (d s : Reg) : instruction := .Make_instruction_C (.C_MV (.Regidx d, .Regidx s))
abbrev cAdd (d s : Reg) : instruction := .Make_instruction_C (.C_ADD (.Regidx d, .Regidx s))
abbrev cStatus (imm : BitVec 6) : instruction := .Make_instruction_C (.C_LI (imm, .Regidx 10))
abbrev cJump : instruction := .Make_instruction_C (.C_J 2)
abbrev cReturn : instruction := .Make_instruction_C (.C_JR (.Regidx 1))
abbrev cAdjust (imm : BitVec 6) : instruction := .Make_instruction_C (.C_ADDI16SP imm)
abbrev cSave (off : BitVec 6) (r : Reg) : instruction :=
  .Make_instruction_C (.C_SDSP (off, .Regidx r))
abbrev cLoad (off : BitVec 6) (r : Reg) : instruction :=
  .Make_instruction_C (.C_LDSP (off, .Regidx r))

structure Decoded where
  offset : Nat
  width : Nat
  encoding : Nat
  ins : instruction

def compressed (off encoding : Nat) (i : instruction) : Decoded := ⟨off, 2, encoding, i⟩
def standard (off encoding : Nat) (i : instruction) : Decoded := ⟨off, 4, encoding, i⟩

def prologue : List Decoded := [
  compressed 0 0x7159 (cAdjust 0x39),
  compressed 2 0xe806 (cSave 2 1),
  compressed 4 0xec26 (cSave 3 9),
  compressed 6 0xf04a (cSave 4 18),
  compressed 8 0xf44e (cSave 5 19),
  compressed 10 0xf852 (cSave 6 20),
  compressed 12 0xfc56 (cSave 7 21),
  compressed 14 0xe0da (cSave 8 22),
  compressed 16 0xe4de (cSave 9 23),
  compressed 18 0xe8e2 (cSave 10 24),
  compressed 20 0xece6 (cSave 11 25),
  compressed 22 0xf0ea (cSave 12 26),
  compressed 24 0x892e (cMove 18 11),
  compressed 26 0x89b2 (cMove 19 12)
]

def constantLoad : Preset → List Decoded
  | .mainnet =>
    [standard 28 0x00290b37 (.Make_instruction_U (.UTYPE (0x290, .Regidx 22, .LUI))),
     standard 32 0x1e8b0b13 (addi 22 22 0x1e8)]
  | .minimal =>
    [compressed 28 0x6b09 (.Make_instruction_C (.C_LUI (2, .Regidx 22))),
     standard 30 0xbe8b0b13 (addi 22 22 0xbe8)]

def core : List Decoded := [
  standard 36 0x00053303 (load64 6 10 0),
  standard 40 0x00093383 (load64 7 18 0),
  compressed 44 0x931e (cAdd 6 7),
  standard 46 0x08736063 (branch 6 7 128 .BLTU),
  standard 50 0x08800393 (addi 7 0 136),
  standard 54 0x02733e33 (multiply 28 mulHigh),
  standard 58 0x060e1a63 (branch 28 0 116 .BNE),
  standard 62 0x02730333 (multiply 6 mulLow),
  standard 66 0x006b0e33 (alu 28 22 6 .ADD),
  standard 70 0x076e6463 (branch 28 22 104 .BLTU),
  compressed 74 0x8b72 (cMove 22 28),
  standard 76 0x00893303 (load64 6 18 8),
  standard 80 0x04800393 (addi 7 0 72),
  standard 84 0x02733e33 (multiply 28 mulHigh),
  standard 88 0x040e1b63 (branch 28 0 86 .BNE),
  standard 92 0x02730333 (multiply 6 mulLow),
  standard 96 0x006b0e33 (alu 28 22 6 .ADD),
  standard 100 0x056e6563 (branch 28 22 74 .BLTU),
  compressed 104 0x8b72 (cMove 22 28),
  standard 106 0x03093303 (load64 6 18 48),
  standard 110 0x02000393 (addi 7 0 32),
  standard 114 0x02733e33 (multiply 28 mulHigh),
  standard 118 0x020e1c63 (branch 28 0 56 .BNE),
  standard 122 0x02730333 (multiply 6 mulLow),
  standard 126 0x006b0e33 (alu 28 22 6 .ADD),
  standard 130 0x036e6663 (branch 28 22 44 .BLTU),
  compressed 134 0x8b72 (cMove 22 28),
  standard 136 0x03893303 (load64 6 18 56),
  standard 140 0x35000393 (addi 7 0 848),
  standard 144 0x02733e33 (multiply 28 mulHigh),
  standard 148 0x000e1d63 (branch 28 0 26 .BNE),
  standard 152 0x02730333 (multiply 6 mulLow),
  standard 156 0x006b0e33 (alu 28 22 6 .ADD),
  standard 160 0x016e6763 (branch 28 22 14 .BLTU),
  compressed 164 0x8b72 (cMove 22 28),
  standard 166 0x0169b023 storeSize,
  compressed 170 0x4501 (cStatus 0),
  compressed 172 0xa011 cJump,
  compressed 174 0x4511 (cStatus 4)
]

def suffix : List Decoded := [
  compressed 176 0x60c2 (cLoad 2 1),
  compressed 178 0x64e2 (cLoad 3 9),
  compressed 180 0x7902 (cLoad 4 18),
  compressed 182 0x79a2 (cLoad 5 19),
  compressed 184 0x7a42 (cLoad 6 20),
  compressed 186 0x7ae2 (cLoad 7 21),
  compressed 188 0x6b06 (cLoad 8 22),
  compressed 190 0x6ba6 (cLoad 9 23),
  compressed 192 0x6c46 (cLoad 10 24),
  compressed 194 0x6ce6 (cLoad 11 25),
  compressed 196 0x7d06 (cLoad 12 26),
  compressed 198 0x6165 (cAdjust 7),
  compressed 200 0x8082 cReturn
]

def program (p : Preset) : List Decoded :=
  prologue ++ constantLoad p ++ ((core ++ suffix).map fun i => { i with offset := bodyOffset p i.offset })

def encode (r : Decoded) : List (BitVec 8) :=
  (List.range r.width).map fun j => BitVec.ofNat 8 (r.encoding / 256 ^ j)

theorem programEncoding (p : Preset) :
    ((program p).flatMap encode) = (List.range (bodySize p)).map (linkedByte p) := by
  cases p <;> decide

theorem layoutFollows (p : Preset) :
    (program p).foldl
      (fun (expected, ok) i => (i.offset + i.width, ok && expected == i.offset))
      (0, true) = (bodySize p, true) := by
  cases p <;> decide

theorem spanCount (p : Preset) : (program p).length = 68 := by
  cases p <;> decide

end Lantern.Proofs.RISCV64.lantern_initialize_beacon_state_from_eth1_size

import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases
import LanternReference.PubkeyCacheInit
import LanternModels.RISCV64.lantern_pubkey_cache_initImage
import LanternProofs.RISCV64.SailDataHelpers

namespace Lantern.Proofs.RISCV64.lantern_pubkey_cache_init

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64 Lantern.Models.RISCV64.lantern_pubkey_cache_init
open Lantern.Reference Lantern.Reference.PubkeyCacheInit
open Lantern.Reference.PubkeyCacheSize (fixedBytes maxValidators)
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

def presetBytes : Preset → ByteArray
  | .mainnet => bytes0
  | .minimal => bytes1

def presetRelocations : Preset → List Relocation
  | .mainnet => relocations0
  | .minimal => relocations1

theorem bodySize (p : Preset) : (presetBytes p).size = 168 := by cases p <;> decide

/-- Patch the three local R_RISCV_BRANCH sites, preserving length and register fields. -/
def linkedByte (p : Preset) (i : Nat) : BitVec 8 :=
  let raw := if h : i < (presetBytes p).size then (presetBytes p)[i].toBitVec else 0
  if presetRelocations p ==
    [⟨0x24, ".local+0x98", "R_RISCV_BRANCH"⟩, ⟨0x40, ".local+0xa0", "R_RISCV_BRANCH"⟩,
     ⟨0x7c, ".local+0x90", "R_RISCV_BRANCH"⟩] then
    match i with
    | 0x25 => 0x6a
    | 0x27 | 0x43 => 0x06
    | 0x7d => 0x8a
    | _ => raw
  else raw

abbrev addi (rd rs : BitVec 5) (imm : BitVec 12) : instruction :=
  .Make_instruction_I (.ITYPE (imm, .Regidx rs, .Regidx rd, .ADDI))
abbrev slli (rd : BitVec 5) (imm : BitVec 6) : instruction :=
  .Make_instruction_S (.SHIFTIOP (imm, .Regidx rd, .Regidx rd, .SLLI))
abbrev lui (rd : BitVec 5) (imm : BitVec 20) : instruction :=
  .Make_instruction_U (.UTYPE (imm, .Regidx rd, .LUI))
abbrev load64 (rd rs : BitVec 5) : instruction :=
  .Make_instruction_L (.LOAD (0, .Regidx rs, .Regidx rd, false, 8))
abbrev write64 (rs base : BitVec 5) (off : BitVec 12) : instruction :=
  .Make_instruction_S (.STORE (off, .Regidx rs, .Regidx base, 8))
abbrev add (rd rs1 rs2 : BitVec 5) : instruction :=
  .Make_instruction_R (.RTYPE (.Regidx rs2, .Regidx rs1, .Regidx rd, .ADD))
abbrev branch (rs1 rs2 : BitVec 5) (jump : BitVec 13) (op : bop) : instruction :=
  .Make_instruction_B (.BTYPE (jump, .Regidx rs2, .Regidx rs1, op))
abbrev mulOp : mul_op := ⟨.Low, .Signed, .Signed⟩
abbrev multiply : instruction :=
  .Make_instruction_M (.MUL (.Regidx 6, .Regidx 5, .Regidx 7, mulOp))
abbrev returnInst : instruction :=
  .Make_instruction_J (.JALR (0, .Regidx 1, .Regidx 0))

def limitLow (p : Preset) : BitVec 12 := BitVec.ofNat 12 (maxValidators p)
def fixedLo (p : Preset) : BitVec 12 := BitVec.ofNat 12 (fixedBytes p)
def fixedHi (p : Preset) : BitVec 20 := BitVec.ofNat 20 (fixedBytes p / 4096)

def instructions (p : Preset) : Array instruction := #[
  load64 5 10, lui 6 0xd8, addi 6 6 0x943, slli 6 12, addi 6 6 0x5e5, slli 6 13,
  addi 6 6 0x179, slli 6 12, addi 6 6 (limitLow p), branch 6 5 116 .BLTU, addi 6 0 152,
  multiply, lui 28 (fixedHi p), addi 28 28 (fixedLo p), add 7 7 28, load64 29 11,
  branch 29 7 96 .BLTU, addi 7 0 128, write64 7 11 8, write64 28 11 16, write64 5 11 24,
  write64 0 11 32, lui 7 0x2000, addi 7 7 (-16), write64 7 11 40, lui 7 0x2000, addi 7 7 32,
  add 7 11 7, write64 0 7 0, addi 28 28 (-152), add 7 11 28, branch 5 0 20 .BEQ,
  addi 7 7 152, write64 0 7 0, addi 5 5 (-1), branch 5 0 (-12) .BNE,
  addi 10 0 0, returnInst, addi 10 0 4, returnInst, addi 10 0 1, returnInst
]

theorem linkedBranches (p : Preset) :
    wordAt (linkedByte p) 0x24 = 0x06536a63#32 ∧
    wordAt (linkedByte p) 0x40 = 0x067ee063#32 ∧
    wordAt (linkedByte p) 0x7c = 0x00028a63#32 ∧
    wordAt (linkedByte p) 0x8c = 0xfe029ae3#32 := by cases p <;> decide

def linkedWords : Preset → Array (BitVec 32)
  | .mainnet => #[
      0x00053283#32, 0x000d8337#32, 0x94330313#32, 0x00c31313#32, 0x5e530313#32, 0x00d31313#32,
      0x17930313#32, 0x00c31313#32, 0x41a30313#32, 0x06536a63#32, 0x09800313#32, 0x026283b3#32,
      0x02001e37#32, 0x060e0e13#32, 0x01c383b3#32, 0x0005be83#32, 0x067ee063#32, 0x08000393#32,
      0x0075b423#32, 0x01c5b823#32, 0x0055bc23#32, 0x0205b023#32, 0x020003b7#32, 0xff038393#32,
      0x0275b423#32, 0x020003b7#32, 0x02038393#32, 0x007583b3#32, 0x0003b023#32, 0xf68e0e13#32,
      0x01c583b3#32, 0x00028a63#32, 0x09838393#32, 0x0003b023#32, 0xfff28293#32, 0xfe029ae3#32,
      0x00000513#32, 0x00008067#32, 0x00400513#32, 0x00008067#32, 0x00100513#32, 0x00008067#32
    ]
  | .minimal => #[
      0x00053283#32, 0x000d8337#32, 0x94330313#32, 0x00c31313#32, 0x5e530313#32, 0x00d31313#32,
      0x17930313#32, 0x00c31313#32, 0x43330313#32, 0x06536a63#32, 0x09800313#32, 0x026283b3#32,
      0x02000e37#32, 0x160e0e13#32, 0x01c383b3#32, 0x0005be83#32, 0x067ee063#32, 0x08000393#32,
      0x0075b423#32, 0x01c5b823#32, 0x0055bc23#32, 0x0205b023#32, 0x020003b7#32, 0xff038393#32,
      0x0275b423#32, 0x020003b7#32, 0x02038393#32, 0x007583b3#32, 0x0003b023#32, 0xf68e0e13#32,
      0x01c583b3#32, 0x00028a63#32, 0x09838393#32, 0x0003b023#32, 0xfff28293#32, 0xfe029ae3#32,
      0x00000513#32, 0x00008067#32, 0x00400513#32, 0x00008067#32, 0x00100513#32, 0x00008067#32
    ]

theorem linkedWord (p : Preset) (i : Fin 42) :
    wordAt (linkedByte p) (4 * i.val) = (linkedWords p)[i.val]! := by
  cases p <;> decide +revert

private theorem runM (m : SailMachine) (b : ScalarBoard m) :
    (currentlyEnabled .Ext_M).run m = .ok true m := by
  rw [currentlyEnabled.eq_def]
  have hm : _get_Misa_M 0x800000000014112d#64 = 1#1 := by decide
  simp [hartSupports, run_andM, run_map, run_readRegister m b.misa, hm]

theorem decodeWord (p : Preset) (m : SailMachine) (b : ScalarBoard m) (i : Fin 42) :
    (ext_decode (wordAt (linkedByte p) (4 * i.val))).run m =
      .ok (instructions p)[i.val]! m := by
  rw [linkedWord p i]
  cases p <;> fin_cases i <;>
    (change (encdec_backwards _).run m = _
     unfold encdec_backwards
     simp (config := {decide := true}) [linkedWords, instructions, limitLow, fixedLo, fixedHi,
       PubkeyCacheSize.maxValidators_mainnet, PubkeyCacheSize.maxValidators_minimal,
       PubkeyCacheSize.prefix_mainnet, PubkeyCacheSize.prefix_minimal,
       run_map, run_andM, run_orM, run_encdec_reg_ok, run_pause_ok, runM m b,
       run_zicfilp_off m b.bare, bne_regidx, zreg, Functions.xlen, Sail.BitVec.extractLsb,
       BitVec.extractLsb, encdec_bop_backwards, encdec_iop_backwards, encdec_uop_backwards,
       encdec_mul_op_backwards])

end Lantern.Proofs.RISCV64.lantern_pubkey_cache_init

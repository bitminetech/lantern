import LanternReference.PubkeyCacheSize
import LanternModels.RISCV64.lantern_pubkey_cache_sizeImage
import LanternProofs.RISCV64.SailDataHelpers

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_pubkey_cache_size

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64 Lantern.Models.RISCV64.lantern_pubkey_cache_size
open Lantern.Reference Lantern.Reference.PubkeyCacheSize
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

def presetBytes : Preset → ByteArray
  | .mainnet => bytes0
  | .minimal => bytes1

def presetRelocations : Preset → List Relocation
  | .mainnet => relocations0
  | .minimal => relocations1

def imageBytes (i : Nat) : ByteArray := if i = 0 then bytes0 else bytes1

theorem variantBytes (v : Variant) (hv : v ∈ variants) :
    imageBytes v.imageIdx = presetBytes v.preset := by
  have h : ∀ i : Fin variants.length,
      imageBytes variants[i.val].imageIdx = presetBytes variants[i.val].preset := by decide
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem hv
  rw [← he]
  exact h ⟨i, hi⟩

theorem bodySize (p : Preset) : (presetBytes p).size = 76 := by cases p <;> decide

/-- Resolve the local R_RISCV_BRANCH from +0x22 to +0x44. Its expected
displacement is +0x22 and the instruction encodes BLTU t1,t0. -/
def linkedByte (p : Preset) (i : Nat) : BitVec 8 :=
  let raw := if h : i < (presetBytes p).size then (presetBytes p)[i].toBitVec else 0
  if presetRelocations p == [⟨0x22, ".local+0x44", "R_RISCV_BRANCH"⟩] then
    if i = 0x23 then 0x61 else if i = 0x25 then 0x02 else raw
  else raw

def limitLow (p : Preset) : BitVec 12 := BitVec.ofNat 12 (maxValidators p) &&& 0x7ff
def prefixHi (p : Preset) : BitVec 20 := BitVec.ofNat 20 (fixedBytes p / 4096)
def prefixLow (p : Preset) : BitVec 12 := BitVec.ofNat 12 (fixedBytes p % 4096)

abbrev addi (rd rs : BitVec 5) (imm : BitVec 12) : instruction :=
  .Make_instruction_I (.ITYPE (imm, .Regidx rs, .Regidx rd, .ADDI))
abbrev cslli (rd : BitVec 5) (imm : BitVec 6) : instruction :=
  .Make_instruction_C (.C_SLLI (imm, .Regidx rd))
abbrev lui (rd : BitVec 5) (imm : BitVec 20) : instruction :=
  .Make_instruction_U (.UTYPE (imm, .Regidx rd, .LUI))
abbrev cStatus (imm : BitVec 6) : instruction := .Make_instruction_C (.C_LI (imm, .Regidx 10))
abbrev subSp : instruction := .Make_instruction_C (.C_ADDI (0x20, .Regidx 2))
abbrev saveRa : instruction := .Make_instruction_C (.C_SDSP (2, .Regidx 1))
abbrev loadCount : instruction := .Make_instruction_L (.LOAD (0, .Regidx 10, .Regidx 5, false, 8))
abbrev mulOp : mul_op := { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed }
abbrev multiply : instruction := .Make_instruction_M (.MUL (.Regidx 6, .Regidx 5, .Regidx 5, mulOp))
abbrev addFixed : instruction := .Make_instruction_C (.C_ADD (.Regidx 5, .Regidx 6))
abbrev storeSize : instruction := .Make_instruction_S (.STORE (0, .Regidx 5, .Regidx 11, 8))
abbrev branch : instruction := .Make_instruction_B (.BTYPE (0x022, .Regidx 5, .Regidx 6, .BLTU))
abbrev restoreRa : instruction := .Make_instruction_C (.C_LDSP (2, .Regidx 1))
abbrev addSp : instruction := .Make_instruction_C (.C_ADDI16SP 2)
abbrev returnInst : instruction := .Make_instruction_C (.C_JR (.Regidx 1))

def commonPrefix (p : Preset) : List (Nat × instruction) :=
  [(0x00, subSp), (0x02, saveRa), (0x04, loadCount), (0x08, lui 6 0xd8), (0x0c, addi 6 6 0x943),
    (0x10, cslli 6 12), (0x12, addi 6 6 0x5e5), (0x16, cslli 6 13), (0x18, addi 6 6 0x179),
    (0x1c, cslli 6 12), (0x1e, addi 6 6 (limitLow p)), (0x22, branch)]

def path (p : Preset) (fit : Bool) : List (Nat × instruction) :=
  commonPrefix p ++ if fit then
    [(0x26, addi 6 0 152), (0x2a, multiply), (0x2e, lui 6 (prefixHi p)),
      (0x32, addi 6 6 (prefixLow p)), (0x36, addFixed), (0x38, storeSize), (0x3c, cStatus 0),
      (0x3e, restoreRa), (0x40, addSp), (0x42, returnInst)]
  else [(0x44, cStatus 4), (0x46, restoreRa), (0x48, addSp), (0x4a, returnInst)]

def cpuStep (s : CPU) : instruction → CPU
  | .Make_instruction_I (.ITYPE (imm, .Regidx rs, .Regidx rd, .ADDI)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg rs + imm.signExtend 64)
  | .Make_instruction_U (.UTYPE (imm, .Regidx rd, .LUI)) =>
      cpuPut (cpuAdvance s 4) rd ((imm ++ 0#12).signExtend 64)
  | .Make_instruction_L (.LOAD (imm, .Regidx rs, .Regidx rd, false, 8)) =>
      cpuPut (cpuAdvance s 4) rd (read64Mem s.mem (s.reg rs + imm.signExtend 64))
  | .Make_instruction_S (.STORE (imm, .Regidx rs, .Regidx base, 8)) =>
      { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg base + imm.signExtend 64) (s.reg rs) }
  | .Make_instruction_B (.BTYPE (imm, .Regidx rs, .Regidx base, .BLTU)) =>
      if (s.reg base).toNat < (s.reg rs).toNat then { s with pc := s.pc + imm.signExtend 64 }
      else cpuAdvance s 4
  | .Make_instruction_M (.MUL (.Regidx rs, .Regidx base, .Regidx rd,
      { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed })) =>
      cpuPut (cpuAdvance s 4) rd (s.reg base * s.reg rs)
  | .Make_instruction_C (.C_ADDI (imm, .Regidx rd)) =>
      cpuPut (cpuAdvance s 2) rd (s.reg rd + imm.signExtend 64)
  | .Make_instruction_C (.C_ADDI16SP imm) =>
      cpuPut (cpuAdvance s 2) 2 (s.reg 2 + (imm ++ 0#4).signExtend 64)
  | .Make_instruction_C (.C_SDSP (imm, .Regidx rs)) =>
      { cpuAdvance s 2 with mem := store64Mem s.mem (s.reg 2 + (imm ++ 0#3).zeroExtend 64) (s.reg rs) }
  | .Make_instruction_C (.C_LDSP (imm, .Regidx rd)) =>
      cpuPut (cpuAdvance s 2) rd (read64Mem s.mem (s.reg 2 + (imm ++ 0#3).zeroExtend 64))
  | .Make_instruction_C (.C_LI (imm, .Regidx rd)) =>
      cpuPut (cpuAdvance s 2) rd (imm.signExtend 64)
  | .Make_instruction_C (.C_SLLI (imm, .Regidx rd)) =>
      cpuPut (cpuAdvance s 2) rd (s.reg rd <<< imm.toNat)
  | .Make_instruction_C (.C_ADD (.Regidx rd, .Regidx rs)) =>
      cpuPut (cpuAdvance s 2) rd (s.reg rd + s.reg rs)
  | .Make_instruction_C (.C_JR (.Regidx rs)) =>
      { s with pc := s.reg rs &&& ~~~(1#64) }
  | _ => s

def accesses (s : CPU) : instruction → List DataAccess
  | .Make_instruction_L (.LOAD (imm, .Regidx rs, _, false, 8)) =>
      [⟨false, s.reg rs + imm.signExtend 64, 8⟩]
  | .Make_instruction_S (.STORE (imm, .Regidx _, .Regidx base, 8)) =>
      [⟨true, s.reg base + imm.signExtend 64, 8⟩]
  | .Make_instruction_C (.C_SDSP (imm, _)) =>
      [⟨true, s.reg 2 + (imm ++ 0#3).zeroExtend 64, 8⟩]
  | .Make_instruction_C (.C_LDSP (imm, _)) =>
      [⟨false, s.reg 2 + (imm ++ 0#3).zeroExtend 64, 8⟩]
  | _ => []

abbrev SailWalk := GenericSailWalk isRetIns accesses cpuStep

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 22

theorem linkedBranch (p : Preset) :
    wordAt (linkedByte p) 0x22 = 0x02536163#32 := by cases p <;> decide

end Lantern.Proofs.RISCV64.lantern_pubkey_cache_size

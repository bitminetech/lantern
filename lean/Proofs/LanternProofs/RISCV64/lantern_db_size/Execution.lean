import LanternProofs.DbSize.Arithmetic
import LanternModels.RISCV64.lantern_db_sizeImage
import LanternProofs.RISCV64.SailDataHelpers

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_db_size

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64 Lantern.Models.RISCV64.lantern_db_size
open Lantern.Reference Lantern.Reference.DbSize Lantern.Proofs.DbSize
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

theorem bodySize : bytes0.size = 80 := by decide

def branchOffsets : List Nat := [4, 16, 24, 44, 56, 64]

theorem relocationTargets :
    relocations0 = branchOffsets.map (fun off => ⟨off, ".local+0x4c", "R_RISCV_BRANCH"⟩) := by decide

/-- Apply the B-immediate encoding to each validated local branch relocation. -/
def linkedByte (i : Nat) : BitVec 8 :=
  let raw := if h : i < bytes0.size then bytes0[i].toBitVec else 0
  match branchOffsets.find? (fun off => off ≤ i && i < off + 4) with
  | none => raw
  | some off =>
    let d := 76 - off
    match i - off with
    | 0 => raw ||| BitVec.ofNat 8 (((d / 2048) % 2) * 128)
    | 1 => raw ||| BitVec.ofNat 8 ((d / 2) % 16)
    | 3 => raw ||| BitVec.ofNat 8 (((d / 32) % 64) * 2 + ((d / 4096) % 2) * 128)
    | _ => raw

abbrev addi (rd rs : Reg) (imm : BitVec 12) : instruction :=
  .Make_instruction_I (.ITYPE (imm, .Regidx rs, .Regidx rd, .ADDI))
abbrev alu (rd rs1 rs2 : Reg) (op : rop) : instruction :=
  .Make_instruction_R (.RTYPE (.Regidx rs2, .Regidx rs1, .Regidx rd, op))
abbrev shift (rd rs : Reg) (imm : BitVec 6) (op : sop) : instruction :=
  .Make_instruction_S (.SHIFTIOP (imm, .Regidx rs, .Regidx rd, op))
abbrev br (rs1 rs2 : Reg) (imm : BitVec 13) (op : bop) : instruction :=
  .Make_instruction_B (.BTYPE (imm, .Regidx rs2, .Regidx rs1, op))
abbrev loadRoom (disp : BitVec 12) : instruction :=
  .Make_instruction_L (.LOAD (disp, .Regidx 10, .Regidx 5, false, 8))
abbrev storeSize : instruction := .Make_instruction_S (.STORE (0, .Regidx 7, .Regidx 11, 8))
abbrev mulOp : mul_op := { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed }
abbrev mulhuOp : mul_op := { result_part := .High, signed_rs1 := .Unsigned, signed_rs2 := .Unsigned }
abbrev multiply (rd : Reg) (op : mul_op) : instruction :=
  .Make_instruction_M (.MUL (.Regidx 6, .Regidx 5, .Regidx rd, op))
abbrev cStatus (imm : BitVec 6) : instruction := .Make_instruction_C (.C_LI (imm, .Regidx 10))
abbrev returnInst : instruction := .Make_instruction_C (.C_JR (.Regidx 1))

def instructions : List (Nat × instruction) :=
  [(0, loadRoom 8), (4, br 5 0 72 .BEQ), (8, addi 6 5 (-1)), (12, alu 6 6 5 .AND),
    (16, br 6 0 60 .BNE), (20, shift 6 5 61 .SRLI), (24, br 6 0 52 .BNE),
    (28, shift 7 5 3 .SLLI), (32, loadRoom 0), (36, addi 6 0 104),
    (40, multiply 28 mulhuOp), (44, br 28 0 32 .BNE), (48, multiply 5 mulOp),
    (52, alu 28 7 5 .ADD), (56, br 28 7 20 .BLTU), (60, addi 7 28 64),
    (64, br 7 28 12 .BLTU), (68, storeSize), (72, cStatus 0), (74, returnInst),
    (76, cStatus 4), (78, returnInst)]

def prefixCount : Exit → Nat
  | .zeroRoots => 2
  | .invalidRoots => 5
  | .rootOverflow => 7
  | .slotOverflow => 12
  | .partsOverflow => 15
  | .fixedOverflow => 17
  | .success => 20

def path (exit : Exit) : List (Nat × instruction) :=
  instructions.take (prefixCount exit) ++ if exit = .success then [] else instructions.drop 20

def cpuStep (s : CPU) : instruction → CPU
  | .Make_instruction_I (.ITYPE (imm, .Regidx rs, .Regidx rd, .ADDI)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg rs + imm.signExtend 64)
  | .Make_instruction_R (.RTYPE (.Regidx rs2, .Regidx rs1, .Regidx rd, .ADD)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg rs1 + s.reg rs2)
  | .Make_instruction_R (.RTYPE (.Regidx rs2, .Regidx rs1, .Regidx rd, .AND)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg rs1 &&& s.reg rs2)
  | .Make_instruction_S (.SHIFTIOP (imm, .Regidx rs, .Regidx rd, .SRLI)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg rs >>> imm.toNat)
  | .Make_instruction_S (.SHIFTIOP (imm, .Regidx rs, .Regidx rd, .SLLI)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg rs <<< imm.toNat)
  | .Make_instruction_L (.LOAD (imm, .Regidx rs, .Regidx rd, false, 8)) =>
      cpuPut (cpuAdvance s 4) rd (read64Mem s.mem (s.reg rs + imm.signExtend 64))
  | .Make_instruction_S (.STORE (imm, .Regidx rs, .Regidx base, 8)) =>
      { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg base + imm.signExtend 64) (s.reg rs) }
  | .Make_instruction_B (.BTYPE (imm, .Regidx rs2, .Regidx rs1, op)) =>
      if (match op with
          | .BEQ => decide (s.reg rs1 = s.reg rs2)
          | .BNE => decide (s.reg rs1 ≠ s.reg rs2)
          | .BLTU => decide ((s.reg rs1).toNat < (s.reg rs2).toNat)
          | _ => false) then { s with pc := s.pc + imm.signExtend 64 }
      else cpuAdvance s 4
  | .Make_instruction_M (.MUL (.Regidx rs2, .Regidx rs1, .Regidx rd, op)) =>
      cpuPut (cpuAdvance s 4) rd (mult_to_bits_half (l := 64) op.signed_rs1 op.signed_rs2
        (s.reg rs1) (s.reg rs2) op.result_part)
  | .Make_instruction_C (.C_LI (imm, .Regidx rd)) =>
      cpuPut (cpuAdvance s 2) rd (imm.signExtend 64)
  | .Make_instruction_C (.C_JR (.Regidx rs)) =>
      { s with pc := s.reg rs &&& ~~~(1#64) }
  | _ => s

def accesses (s : CPU) : instruction → List DataAccess
  | .Make_instruction_L (.LOAD (imm, .Regidx rs, _, false, 8)) =>
      [⟨false, s.reg rs + imm.signExtend 64, 8⟩]
  | .Make_instruction_S (.STORE (imm, .Regidx _, .Regidx base, 8)) =>
      [⟨true, s.reg base + imm.signExtend 64, 8⟩]
  | _ => []

abbrev SailWalk := GenericSailWalk isRetIns accesses cpuStep

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 20

end Lantern.Proofs.RISCV64.lantern_db_size

import LanternProofs.SeenSize.Arithmetic
import LanternModels.RISCV64.lantern_seen_sizeImage
import LanternProofs.RISCV64.SailDataHelpers

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_seen_size

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64 Lantern.Models.RISCV64.lantern_seen_size
open Lantern.Reference Lantern.Reference.SeenSize Lantern.Proofs.SeenSize
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxRecDepth 16000

theorem bodySize : bytes0.size = 152 := by decide

def branches : List (Nat × Nat) :=
  [(24, 148), (34, 42), (66, 148), (78, 148), (92, 148), (104, 148), (112, 148),
    (124, 148), (134, 148)]

theorem relocationTargets :
    relocations0 = [
      ⟨24, ".local+0x94", "R_RISCV_BRANCH"⟩,
      ⟨34, ".local+0x2a", "R_RISCV_BRANCH"⟩,
      ⟨40, ".local+0x22", "R_RISCV_RVC_JUMP"⟩,
      ⟨66, ".local+0x94", "R_RISCV_BRANCH"⟩,
      ⟨78, ".local+0x94", "R_RISCV_BRANCH"⟩,
      ⟨92, ".local+0x94", "R_RISCV_BRANCH"⟩,
      ⟨104, ".local+0x94", "R_RISCV_BRANCH"⟩,
      ⟨112, ".local+0x94", "R_RISCV_BRANCH"⟩,
      ⟨124, ".local+0x94", "R_RISCV_BRANCH"⟩,
      ⟨134, ".local+0x94", "R_RISCV_BRANCH"⟩] := by decide

/-- Validated local B- and CJ-immediates, with a signed six-byte back edge. -/
def linkedByte (i : Nat) : BitVec 8 :=
  let raw := if h : i < bytes0.size then bytes0[i].toBitVec else 0
  if i = 40 then raw ||| 0xec
  else if i = 41 then raw ||| 0x1f
  else match branches.find? (fun (off, _) => off ≤ i && i < off + 4) with
  | none => raw
  | some (off, dest) =>
    let d := dest - off
    match i - off with
    | 0 => raw ||| BitVec.ofNat 8 (((d / 2048) % 2) * 128)
    | 1 => raw ||| BitVec.ofNat 8 ((d / 2) % 16)
    | 3 => raw ||| BitVec.ofNat 8 (((d / 32) % 64) * 2 + ((d / 4096) % 2) * 128)
    | _ => raw

theorem backEdge : (BitVec.ofNat 11 2045 ++ 0#1).signExtend 64 = -6#64 := by decide

abbrev imm (rd rs : Reg) (v : BitVec 12) (op : iop) : instruction :=
  .Make_instruction_I (.ITYPE (v, .Regidx rs, .Regidx rd, op))
abbrev alu (rd rs1 rs2 : Reg) (op : rop) : instruction :=
  .Make_instruction_R (.RTYPE (.Regidx rs2, .Regidx rs1, .Regidx rd, op))
abbrev shift (rd rs : Reg) (v : BitVec 6) (op : sop) : instruction :=
  .Make_instruction_S (.SHIFTIOP (v, .Regidx rs, .Regidx rd, op))
abbrev br (rs1 rs2 : Reg) (v : BitVec 13) (op : bop) : instruction :=
  .Make_instruction_B (.BTYPE (v, .Regidx rs2, .Regidx rs1, op))
abbrev loadRoom (rd : Reg) (disp : BitVec 12) : instruction :=
  .Make_instruction_L (.LOAD (disp, .Regidx 10, .Regidx rd, false, 8))
abbrev storeSize : instruction := .Make_instruction_S (.STORE (0, .Regidx 30, .Regidx 11, 8))
abbrev mulOp : mul_op := { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed }
abbrev mulhuOp : mul_op := { result_part := .High, signed_rs1 := .Unsigned, signed_rs2 := .Unsigned }
abbrev multiply (rd rs1 rs2 : Reg) (op : mul_op) : instruction :=
  .Make_instruction_M (.MUL (.Regidx rs2, .Regidx rs1, .Regidx rd, op))
abbrev cLi (rd : Reg) (v : BitVec 6) : instruction := .Make_instruction_C (.C_LI (v, .Regidx rd))
abbrev cSll (rd : Reg) (v : BitVec 6) : instruction := .Make_instruction_C (.C_SLLI (v, .Regidx rd))
abbrev cAddi (rd : Reg) (v : BitVec 6) : instruction := .Make_instruction_C (.C_ADDI (v, .Regidx rd))
abbrev cAdd (rd rs : Reg) : instruction := .Make_instruction_C (.C_ADD (.Regidx rd, .Regidx rs))
abbrev cMv (rd rs : Reg) : instruction := .Make_instruction_C (.C_MV (.Regidx rd, .Regidx rs))
abbrev jumpBack : instruction := .Make_instruction_C (.C_J 2045)
abbrev returnInst : instruction := .Make_instruction_C (.C_JR (.Regidx 1))

def instructions : List (Nat × instruction) :=
  [(0, loadRoom 5 0), (4, loadRoom 6 8), (8, loadRoom 7 16), (12, loadRoom 28 24),
    (16, imm 29 0 112 .ADDI), (20, shift 30 5 31 .SRLI), (24, br 30 0 124 .BNE),
    (28, shift 31 5 1 .SLLI), (32, cLi 30 1),
    (34, br 30 31 8 .BGEU), (38, cSll 30 1), (40, jumpBack),
    (42, cSll 30 2), (44, cAddi 30 7), (46, imm 30 30 (-8) .ANDI),
    (50, cAdd 29 30), (52, shift 30 5 5 .SLLI), (56, cAdd 29 30),
    (58, imm 30 0 320 .ADDI), (62, multiply 31 6 30 mulhuOp), (66, br 31 0 82 .BNE),
    (70, multiply 30 6 30 mulOp), (74, alu 31 29 30 .ADD), (78, br 31 29 70 .BLTU),
    (82, cMv 29 31), (84, imm 30 0 48 .ADDI), (88, multiply 31 7 30 mulhuOp),
    (92, br 31 0 56 .BNE), (96, multiply 30 7 30 mulOp), (100, alu 31 29 30 .ADD),
    (104, br 31 29 44 .BLTU), (108, alu 30 31 28 .ADD), (112, br 30 31 36 .BLTU),
    (116, loadRoom 7 32), (120, shift 31 7 57 .SRLI), (124, br 31 0 24 .BNE),
    (128, cSll 7 7), (130, alu 31 30 7 .ADD), (134, br 31 30 14 .BLTU),
    (138, cMv 30 31), (140, storeSize), (144, cLi 10 0), (146, returnInst),
    (148, cLi 10 4), (150, returnInst)]

def cpuStep (s : CPU) : instruction → CPU
  | .Make_instruction_I (.ITYPE (v, .Regidx rs, .Regidx rd, .ADDI)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg rs + v.signExtend 64)
  | .Make_instruction_I (.ITYPE (v, .Regidx rs, .Regidx rd, .ANDI)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg rs &&& v.signExtend 64)
  | .Make_instruction_R (.RTYPE (.Regidx rs2, .Regidx rs1, .Regidx rd, .ADD)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg rs1 + s.reg rs2)
  | .Make_instruction_S (.SHIFTIOP (v, .Regidx rs, .Regidx rd, .SRLI)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg rs >>> v.toNat)
  | .Make_instruction_S (.SHIFTIOP (v, .Regidx rs, .Regidx rd, .SLLI)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg rs <<< v.toNat)
  | .Make_instruction_L (.LOAD (v, .Regidx rs, .Regidx rd, false, 8)) =>
      cpuPut (cpuAdvance s 4) rd (read64Mem s.mem (s.reg rs + v.signExtend 64))
  | .Make_instruction_S (.STORE (v, .Regidx rs, .Regidx base, 8)) =>
      { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg base + v.signExtend 64) (s.reg rs) }
  | .Make_instruction_B (.BTYPE (v, .Regidx rs2, .Regidx rs1, op)) =>
      if (match op with
          | .BNE => decide (s.reg rs1 ≠ s.reg rs2)
          | .BLTU => decide ((s.reg rs1).toNat < (s.reg rs2).toNat)
          | .BGEU => decide ((s.reg rs2).toNat ≤ (s.reg rs1).toNat)
          | _ => false) then { s with pc := s.pc + v.signExtend 64 }
      else cpuAdvance s 4
  | .Make_instruction_M (.MUL (.Regidx rs2, .Regidx rs1, .Regidx rd, op)) =>
      cpuPut (cpuAdvance s 4) rd (mult_to_bits_half (l := 64) op.signed_rs1 op.signed_rs2
        (s.reg rs1) (s.reg rs2) op.result_part)
  | .Make_instruction_C (.C_LI (v, .Regidx rd)) =>
      cpuPut (cpuAdvance s 2) rd (v.signExtend 64)
  | .Make_instruction_C (.C_ADDI (v, .Regidx rd)) =>
      cpuPut (cpuAdvance s 2) rd (s.reg rd + v.signExtend 64)
  | .Make_instruction_C (.C_SLLI (v, .Regidx rd)) =>
      cpuPut (cpuAdvance s 2) rd (s.reg rd <<< v.toNat)
  | .Make_instruction_C (.C_ADD (.Regidx rd, .Regidx rs)) =>
      cpuPut (cpuAdvance s 2) rd (s.reg rd + s.reg rs)
  | .Make_instruction_C (.C_MV (.Regidx rd, .Regidx rs)) =>
      cpuPut (cpuAdvance s 2) rd (s.reg rs)
  | .Make_instruction_C (.C_J v) =>
      { s with pc := s.pc + (v ++ 0#1).signExtend 64 }
  | .Make_instruction_C (.C_JR (.Regidx rs)) =>
      { s with pc := s.reg rs &&& ~~~(1#64) }
  | _ => s

def accesses (s : CPU) : instruction → List DataAccess
  | .Make_instruction_L (.LOAD (v, .Regidx rs, _, false, 8)) =>
      [⟨false, s.reg rs + v.signExtend 64, 8⟩]
  | .Make_instruction_S (.STORE (v, .Regidx _, .Regidx base, 8)) =>
      [⟨true, s.reg base + v.signExtend 64, 8⟩]
  | _ => []

abbrev SailWalk := GenericSailWalk isRetIns accesses cpuStep

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 140

end Lantern.Proofs.RISCV64.lantern_seen_size

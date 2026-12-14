import LanternReference.AllZero
import LanternModels.RISCV64.lantern_all_zeroImage
import LanternProofs.RISCV64.SailDataHelpers

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_all_zero

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64 Lantern.Models.RISCV64.lantern_all_zero
open Lantern.Reference Lantern.Reference.AllZero
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

theorem bodySize : bytes0.size = 52 := by decide

theorem relocationTargets : relocations0 =
    [⟨8, ".local+0x20", "R_RISCV_BRANCH"⟩, ⟨28, ".local+0x8", "R_RISCV_JAL"⟩] := by decide

/-- Linked bytes after applying the B-immediate +24 at 8 and J-immediate −20 at 28. -/
def linkedByte (i : Nat) : BitVec 8 :=
  match i with
  | 9 => 0x8c
  | 29 => 0xf0
  | 30 => 0xdf
  | 31 => 0xfe
  | _ => if h : i < bytes0.size then bytes0[i].toBitVec else 0

abbrev addi (rd rs : Reg) (imm : BitVec 12) : instruction :=
  .Make_instruction_I (.ITYPE (imm, .Regidx rs, .Regidx rd, .ADDI))

abbrev iLength : instruction := .Make_instruction_L (.LOAD (0, .Regidx 11, .Regidx 11, false, 8))
abbrev iInit : instruction := addi 6 0 0
abbrev iTest : instruction := .Make_instruction_B (.BTYPE (24, .Regidx 0, .Regidx 11, .BEQ))
abbrev iByte : instruction := .Make_instruction_L (.LOAD (0, .Regidx 10, .Regidx 5, true, 1))
abbrev iOr : instruction := .Make_instruction_R (.RTYPE (.Regidx 5, .Regidx 6, .Regidx 6, .OR))
abbrev iAdvance : instruction := addi 10 10 1
abbrev iDec : instruction := addi 11 11 (-1)
abbrev iBack : instruction := .Make_instruction_J (.JAL (2097132#21, .Regidx 0#5))
abbrev iFlag : instruction := .Make_instruction_I (.ITYPE (1, .Regidx 6, .Regidx 6, .SLTIU))
abbrev iStore : instruction := .Make_instruction_S (.STORE (0, .Regidx 6, .Regidx 12, 8))
abbrev iClear : instruction := addi 5 0 0
abbrev iOK : instruction := addi 10 0 0
abbrev iRet : instruction := .Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5))

def cpuStep (s : CPU) : instruction → CPU
  | .Make_instruction_I (.ITYPE (imm, .Regidx rs, .Regidx rd, .ADDI)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg rs + imm.signExtend 64)
  | .Make_instruction_I (.ITYPE (imm, .Regidx rs, .Regidx rd, .SLTIU)) =>
      cpuPut (cpuAdvance s 4) rd (if (s.reg rs).toNat < (imm.signExtend 64).toNat then 1 else 0)
  | .Make_instruction_R (.RTYPE (.Regidx rs2, .Regidx rs1, .Regidx rd, .OR)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg rs1 ||| s.reg rs2)
  | .Make_instruction_L (.LOAD (imm, .Regidx rs, .Regidx rd, false, 8)) =>
      cpuPut (cpuAdvance s 4) rd (read64Mem s.mem (s.reg rs + imm.signExtend 64))
  | .Make_instruction_L (.LOAD (imm, .Regidx rs, .Regidx rd, true, 1)) =>
      cpuPut (cpuAdvance s 4) rd ((s.mem (s.reg rs + imm.signExtend 64)).zeroExtend 64)
  | .Make_instruction_S (.STORE (imm, .Regidx rs, .Regidx base, 8)) =>
      { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg base + imm.signExtend 64) (s.reg rs) }
  | .Make_instruction_B (.BTYPE (imm, .Regidx rs2, .Regidx rs1, .BEQ)) =>
      if s.reg rs1 = s.reg rs2 then { s with pc := s.pc + imm.signExtend 64 }
      else cpuAdvance s 4
  | .Make_instruction_J (.JAL (imm, .Regidx 0#5)) =>
      { s with pc := s.pc + imm.signExtend 64 }
  | .Make_instruction_J (.JALR (imm, .Regidx rs, .Regidx 0#5)) =>
      { s with pc := (s.reg rs + imm.signExtend 64) &&& ~~~(1#64) }
  | _ => s

def accesses (s : CPU) : instruction → List DataAccess
  | .Make_instruction_L (.LOAD (imm, .Regidx rs, _, false, 8)) =>
      [⟨false, s.reg rs + imm.signExtend 64, 8⟩]
  | .Make_instruction_L (.LOAD (imm, .Regidx rs, _, true, 1)) =>
      [⟨false, s.reg rs + imm.signExtend 64, 1⟩]
  | .Make_instruction_S (.STORE (imm, .Regidx _, .Regidx base, 8)) =>
      [⟨true, s.reg base + imm.signExtend 64, 8⟩]
  | _ => []

abbrev SailWalk := GenericSailWalk isRetIns accesses cpuStep

def stepBound (m : Lantern.Reference.Memory) (a : Args) : Nat := 6 * count m a + 8

end Lantern.Proofs.RISCV64.lantern_all_zero

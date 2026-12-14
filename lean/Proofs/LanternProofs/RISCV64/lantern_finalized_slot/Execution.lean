import LanternProofs.RISCV64.lantern_db_size.Execution
import LanternModels.RISCV64.lantern_finalized_slotImage
import LanternProofs.RISCV64.SailDataHelpers
import LanternReference.FinalizedSlot

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_finalized_slot

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64 Lantern.Models.RISCV64.lantern_finalized_slot
open Lantern.Reference Lantern.Reference.FinalizedSlot
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

def imageBytes : Preset → ByteArray
  | .mainnet => bytes0
  | .minimal => bytes1

def variantIndex : Preset → Nat
  | .mainnet => 0
  | .minimal => 1

theorem bodySize (p : Preset) : (imageBytes p).size = 32 := by cases p <;> decide

theorem relocationTargets :
    relocations0 = [⟨12, ".local+0x14", "R_RISCV_BRANCH"⟩] ∧ relocations1 = relocations0 := by decide

/-- R_RISCV_BRANCH resolves the forward jump at 12 to the store at 20. -/
def linkedByte (p : Preset) (i : Nat) : BitVec 8 :=
  if h : i < (imageBytes p).size then
    (imageBytes p)[i].toBitVec ||| (if i = 13 then 4 else 0)
  else 0

abbrev addi := lantern_db_size.addi
abbrev insShift := lantern_db_size.shift
abbrev br := lantern_db_size.br
abbrev load : instruction := .Make_instruction_L (.LOAD (0, .Regidx 10, .Regidx 12, false, 8))
abbrev scale (p : Preset) := insShift 13 12 (BitVec.ofNat 6 (shift p)) .SLLI
abbrev limit (p : Preset) := insShift 12 12 (BitVec.ofNat 6 (64 - shift p)) .SRLI
abbrev fits := br 12 0 8 .BEQ
abbrev setMax := addi 13 0 (-1)
abbrev store : instruction := .Make_instruction_S (.STORE (0, .Regidx 13, .Regidx 11, 8))
abbrev setOK := addi 10 0 0
abbrev retInst : instruction := .Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5))

def cpuStep (s : CPU) : instruction → CPU
  | .Make_instruction_J (.JALR (imm, .Regidx rs, .Regidx rd)) =>
      { cpuPut s rd (s.pc + 4) with pc := (s.reg rs + imm.signExtend 64) &&& ~~~(1#64) }
  | i => lantern_db_size.cpuStep s i

abbrev accesses := lantern_db_size.accesses
abbrev SailWalk := GenericSailWalk isRetIns accesses cpuStep

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 8

end Lantern.Proofs.RISCV64.lantern_finalized_slot

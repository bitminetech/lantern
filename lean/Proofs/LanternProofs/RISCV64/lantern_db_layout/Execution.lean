import LanternProofs.DbLayout.Memory
import LanternProofs.RISCV64.lantern_db_size.Execution
import LanternModels.RISCV64.lantern_db_layoutImage
import LanternProofs.RISCV64.SailDataHelpers

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_db_layout

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64 Lantern.Models.RISCV64.lantern_db_layout
open Lantern.Reference Lantern.Reference.DbLayout
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

theorem bodySize : bytes0.size = 44 := by decide

theorem noRelocations : relocations0 = [] := by decide

def linkedByte (i : Nat) : BitVec 8 :=
  if h : i < bytes0.size then bytes0[i].toBitVec else 0

abbrev addi := lantern_db_size.addi
abbrev loadRoom := lantern_db_size.loadRoom
abbrev mulOp := lantern_db_size.mulOp
abbrev multiply := lantern_db_size.multiply
abbrev cStatus := lantern_db_size.cStatus
abbrev returnInst := lantern_db_size.returnInst
abbrev storeWord (src : Reg) (off : BitVec 12) : instruction :=
  .Make_instruction_S (.STORE (off, .Regidx src, .Regidx 11, 8))

def path : List (Nat × instruction) :=
  [(0, loadRoom 0), (4, addi 6 0 64), (8, storeWord 6 0), (12, storeWord 5 8),
   (16, addi 6 0 104), (20, multiply 5 mulOp), (24, addi 5 5 64),
   (28, storeWord 5 16), (32, loadRoom 8), (36, storeWord 5 24),
   (40, cStatus 0), (42, returnInst)]

abbrev cpuStep := lantern_db_size.cpuStep
abbrev accesses := lantern_db_size.accesses

abbrev SailWalk := GenericSailWalk isRetIns accesses cpuStep

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 12

end Lantern.Proofs.RISCV64.lantern_db_layout

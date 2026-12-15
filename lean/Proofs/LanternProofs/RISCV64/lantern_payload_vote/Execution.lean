import LanternReference.PayloadVote
import LanternModels.RISCV64.lantern_payload_voteImage
import LanternProofs.RISCV64.lantern_node_pending.Decode
import LanternProofs.StoreSlotDivision

noncomputable section

set_option maxRecDepth 12000
set_option maxHeartbeats 24000000

namespace Lantern.Proofs.RISCV64.lantern_payload_vote

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64 Lantern.Models.RISCV64.lantern_payload_vote
open Lantern.Reference Lantern.Reference.PayloadVote Lantern.Models
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Proofs.RISCV64.lantern_node_pending (Encoding addi)

abbrev load (dst : Reg) (imm : BitVec 12) : instruction :=
  .Make_instruction_L (.LOAD (imm, .Regidx 10, .Regidx dst, false, 8))
abbrev store (src : Reg) (off : BitVec 12) : instruction := .Make_instruction_S (.STORE (off, .Regidx src, .Regidx 11, 8))
abbrev alu (dst src rhs : Reg) (op : rop) : instruction :=
  .Make_instruction_R (.RTYPE (.Regidx rhs, .Regidx src, .Regidx dst, op))
abbrev shift (dst src : Reg) (imm : BitVec 6) (op : sop) : instruction :=
  .Make_instruction_S (.SHIFTIOP (imm, .Regidx src, .Regidx dst, op))
abbrev branch (x y : Reg) (imm : BitVec 13) (op : bop) : instruction :=
  .Make_instruction_B (.BTYPE (imm, .Regidx y, .Regidx x, op))
abbrev returnInst : instruction := .Make_instruction_J (.JALR (0, .Regidx 1, .Regidx 0))

def program (_ : Preset) : Array (BitVec 32 × instruction) := #[
  (0x04053e03, load 28 64),
  (0x02053e83, load 29 32),
  (0x01de4e33, alu 28 28 29 .XOR),
  (0x03853e83, load 29 56),
  (0x01de7e33, alu 28 28 29 .AND),
  (0x000e0e93, addi 29 28 0),
  (0x001ede93, shift 29 29 1 .SRLI),
  (0x00053f83, load 31 0),
  (0x01fefeb3, alu 29 29 31 .AND),
  (0x01fe7e33, alu 28 28 31 .AND),
  (0x01de0e33, alu 28 28 29 .ADD),
  (0x000e0e93, addi 29 28 0),
  (0x002ede93, shift 29 29 2 .SRLI),
  (0x00853f83, load 31 8),
  (0x01fefeb3, alu 29 29 31 .AND),
  (0x01fe7e33, alu 28 28 31 .AND),
  (0x01de0e33, alu 28 28 29 .ADD),
  (0x000e0e93, addi 29 28 0),
  (0x004ede93, shift 29 29 4 .SRLI),
  (0x01053f83, load 31 16),
  (0x01fefeb3, alu 29 29 31 .AND),
  (0x01fe7e33, alu 28 28 31 .AND),
  (0x01de0e33, alu 28 28 29 .ADD),
  (0x000e0e93, addi 29 28 0),
  (0x008ede93, shift 29 29 8 .SRLI),
  (0x01853f83, load 31 24),
  (0x01fefeb3, alu 29 29 31 .AND),
  (0x01fe7e33, alu 28 28 31 .AND),
  (0x01de0e33, alu 28 28 29 .ADD),
  (0x000e0313, addi 6 28 0),
  (0x05053e03, load 28 80),
  (0x02053e83, load 29 32),
  (0x01de4e33, alu 28 28 29 .XOR),
  (0x04853e83, load 29 72),
  (0x01de7e33, alu 28 28 29 .AND),
  (0x000e0e93, addi 29 28 0),
  (0x001ede93, shift 29 29 1 .SRLI),
  (0x00053f83, load 31 0),
  (0x01fefeb3, alu 29 29 31 .AND),
  (0x01fe7e33, alu 28 28 31 .AND),
  (0x01de0e33, alu 28 28 29 .ADD),
  (0x000e0e93, addi 29 28 0),
  (0x002ede93, shift 29 29 2 .SRLI),
  (0x00853f83, load 31 8),
  (0x01fefeb3, alu 29 29 31 .AND),
  (0x01fe7e33, alu 28 28 31 .AND),
  (0x01de0e33, alu 28 28 29 .ADD),
  (0x000e0e93, addi 29 28 0),
  (0x004ede93, shift 29 29 4 .SRLI),
  (0x01053f83, load 31 16),
  (0x01fefeb3, alu 29 29 31 .AND),
  (0x01fe7e33, alu 28 28 31 .AND),
  (0x01de0e33, alu 28 28 29 .ADD),
  (0x000e0e93, addi 29 28 0),
  (0x008ede93, shift 29 29 8 .SRLI),
  (0x01853f83, load 31 24),
  (0x01fefeb3, alu 29 29 31 .AND),
  (0x01fe7e33, alu 28 28 31 .AND),
  (0x01de0e33, alu 28 28 29 .ADD),
  (0x01c30333, alu 6 6 28 .ADD),
  (0x06053e03, load 28 96),
  (0x02053e83, load 29 32),
  (0x01de4e33, alu 28 28 29 .XOR),
  (0x05853e83, load 29 88),
  (0x01de7e33, alu 28 28 29 .AND),
  (0x000e0e93, addi 29 28 0),
  (0x001ede93, shift 29 29 1 .SRLI),
  (0x00053f83, load 31 0),
  (0x01fefeb3, alu 29 29 31 .AND),
  (0x01fe7e33, alu 28 28 31 .AND),
  (0x01de0e33, alu 28 28 29 .ADD),
  (0x000e0e93, addi 29 28 0),
  (0x002ede93, shift 29 29 2 .SRLI),
  (0x00853f83, load 31 8),
  (0x01fefeb3, alu 29 29 31 .AND),
  (0x01fe7e33, alu 28 28 31 .AND),
  (0x01de0e33, alu 28 28 29 .ADD),
  (0x000e0e93, addi 29 28 0),
  (0x004ede93, shift 29 29 4 .SRLI),
  (0x01053f83, load 31 16),
  (0x01fefeb3, alu 29 29 31 .AND),
  (0x01fe7e33, alu 28 28 31 .AND),
  (0x01de0e33, alu 28 28 29 .ADD),
  (0x000e0e93, addi 29 28 0),
  (0x008ede93, shift 29 29 8 .SRLI),
  (0x01853f83, load 31 24),
  (0x01fefeb3, alu 29 29 31 .AND),
  (0x01fe7e33, alu 28 28 31 .AND),
  (0x01de0e33, alu 28 28 29 .ADD),
  (0x01c30333, alu 6 6 28 .ADD),
  (0x07053e03, load 28 112),
  (0x02053e83, load 29 32),
  (0x01de4e33, alu 28 28 29 .XOR),
  (0x06853e83, load 29 104),
  (0x01de7e33, alu 28 28 29 .AND),
  (0x000e0e93, addi 29 28 0),
  (0x001ede93, shift 29 29 1 .SRLI),
  (0x00053f83, load 31 0),
  (0x01fefeb3, alu 29 29 31 .AND),
  (0x01fe7e33, alu 28 28 31 .AND),
  (0x01de0e33, alu 28 28 29 .ADD),
  (0x000e0e93, addi 29 28 0),
  (0x002ede93, shift 29 29 2 .SRLI),
  (0x00853f83, load 31 8),
  (0x01fefeb3, alu 29 29 31 .AND),
  (0x01fe7e33, alu 28 28 31 .AND),
  (0x01de0e33, alu 28 28 29 .ADD),
  (0x000e0e93, addi 29 28 0),
  (0x004ede93, shift 29 29 4 .SRLI),
  (0x01053f83, load 31 16),
  (0x01fefeb3, alu 29 29 31 .AND),
  (0x01fe7e33, alu 28 28 31 .AND),
  (0x01de0e33, alu 28 28 29 .ADD),
  (0x000e0e93, addi 29 28 0),
  (0x008ede93, shift 29 29 8 .SRLI),
  (0x01853f83, load 31 24),
  (0x01fefeb3, alu 29 29 31 .AND),
  (0x01fe7e33, alu 28 28 31 .AND),
  (0x01de0e33, alu 28 28 29 .ADD),
  (0x01c30333, alu 6 6 28 .ADD),
  (0x08053e03, load 28 128),
  (0x02053e83, load 29 32),
  (0x01de4e33, alu 28 28 29 .XOR),
  (0x07853e83, load 29 120),
  (0x01de7e33, alu 28 28 29 .AND),
  (0x000e0e93, addi 29 28 0),
  (0x001ede93, shift 29 29 1 .SRLI),
  (0x00053f83, load 31 0),
  (0x01fefeb3, alu 29 29 31 .AND),
  (0x01fe7e33, alu 28 28 31 .AND),
  (0x01de0e33, alu 28 28 29 .ADD),
  (0x000e0e93, addi 29 28 0),
  (0x002ede93, shift 29 29 2 .SRLI),
  (0x00853f83, load 31 8),
  (0x01fefeb3, alu 29 29 31 .AND),
  (0x01fe7e33, alu 28 28 31 .AND),
  (0x01de0e33, alu 28 28 29 .ADD),
  (0x000e0e93, addi 29 28 0),
  (0x004ede93, shift 29 29 4 .SRLI),
  (0x01053f83, load 31 16),
  (0x01fefeb3, alu 29 29 31 .AND),
  (0x01fe7e33, alu 28 28 31 .AND),
  (0x01de0e33, alu 28 28 29 .ADD),
  (0x000e0e93, addi 29 28 0),
  (0x008ede93, shift 29 29 8 .SRLI),
  (0x01853f83, load 31 24),
  (0x01fefeb3, alu 29 29 31 .AND),
  (0x01fe7e33, alu 28 28 31 .AND),
  (0x01de0e33, alu 28 28 29 .ADD),
  (0x01c30333, alu 6 6 28 .ADD),
  (0x09053e03, load 28 144),
  (0x02053e83, load 29 32),
  (0x01de4e33, alu 28 28 29 .XOR),
  (0x08853e83, load 29 136),
  (0x01de7e33, alu 28 28 29 .AND),
  (0x000e0e93, addi 29 28 0),
  (0x001ede93, shift 29 29 1 .SRLI),
  (0x00053f83, load 31 0),
  (0x01fefeb3, alu 29 29 31 .AND),
  (0x01fe7e33, alu 28 28 31 .AND),
  (0x01de0e33, alu 28 28 29 .ADD),
  (0x000e0e93, addi 29 28 0),
  (0x002ede93, shift 29 29 2 .SRLI),
  (0x00853f83, load 31 8),
  (0x01fefeb3, alu 29 29 31 .AND),
  (0x01fe7e33, alu 28 28 31 .AND),
  (0x01de0e33, alu 28 28 29 .ADD),
  (0x000e0e93, addi 29 28 0),
  (0x004ede93, shift 29 29 4 .SRLI),
  (0x01053f83, load 31 16),
  (0x01fefeb3, alu 29 29 31 .AND),
  (0x01fe7e33, alu 28 28 31 .AND),
  (0x01de0e33, alu 28 28 29 .ADD),
  (0x000e0e93, addi 29 28 0),
  (0x008ede93, shift 29 29 8 .SRLI),
  (0x01853f83, load 31 24),
  (0x01fefeb3, alu 29 29 31 .AND),
  (0x01fe7e33, alu 28 28 31 .AND),
  (0x01de0e33, alu 28 28 29 .ADD),
  (0x01c30333, alu 6 6 28 .ADD),
  (0x0a053e03, load 28 160),
  (0x02053e83, load 29 32),
  (0x01de4e33, alu 28 28 29 .XOR),
  (0x09853e83, load 29 152),
  (0x01de7e33, alu 28 28 29 .AND),
  (0x000e0e93, addi 29 28 0),
  (0x001ede93, shift 29 29 1 .SRLI),
  (0x00053f83, load 31 0),
  (0x01fefeb3, alu 29 29 31 .AND),
  (0x01fe7e33, alu 28 28 31 .AND),
  (0x01de0e33, alu 28 28 29 .ADD),
  (0x000e0e93, addi 29 28 0),
  (0x002ede93, shift 29 29 2 .SRLI),
  (0x00853f83, load 31 8),
  (0x01fefeb3, alu 29 29 31 .AND),
  (0x01fe7e33, alu 28 28 31 .AND),
  (0x01de0e33, alu 28 28 29 .ADD),
  (0x000e0e93, addi 29 28 0),
  (0x004ede93, shift 29 29 4 .SRLI),
  (0x01053f83, load 31 16),
  (0x01fefeb3, alu 29 29 31 .AND),
  (0x01fe7e33, alu 28 28 31 .AND),
  (0x01de0e33, alu 28 28 29 .ADD),
  (0x000e0e93, addi 29 28 0),
  (0x008ede93, shift 29 29 8 .SRLI),
  (0x01853f83, load 31 24),
  (0x01fefeb3, alu 29 29 31 .AND),
  (0x01fe7e33, alu 28 28 31 .AND),
  (0x01de0e33, alu 28 28 29 .ADD),
  (0x01c30333, alu 6 6 28 .ADD),
  (0x0b053e03, load 28 176),
  (0x02053e83, load 29 32),
  (0x01de4e33, alu 28 28 29 .XOR),
  (0x0a853e83, load 29 168),
  (0x01de7e33, alu 28 28 29 .AND),
  (0x000e0e93, addi 29 28 0),
  (0x001ede93, shift 29 29 1 .SRLI),
  (0x00053f83, load 31 0),
  (0x01fefeb3, alu 29 29 31 .AND),
  (0x01fe7e33, alu 28 28 31 .AND),
  (0x01de0e33, alu 28 28 29 .ADD),
  (0x000e0e93, addi 29 28 0),
  (0x002ede93, shift 29 29 2 .SRLI),
  (0x00853f83, load 31 8),
  (0x01fefeb3, alu 29 29 31 .AND),
  (0x01fe7e33, alu 28 28 31 .AND),
  (0x01de0e33, alu 28 28 29 .ADD),
  (0x000e0e93, addi 29 28 0),
  (0x004ede93, shift 29 29 4 .SRLI),
  (0x01053f83, load 31 16),
  (0x01fefeb3, alu 29 29 31 .AND),
  (0x01fe7e33, alu 28 28 31 .AND),
  (0x01de0e33, alu 28 28 29 .ADD),
  (0x000e0e93, addi 29 28 0),
  (0x008ede93, shift 29 29 8 .SRLI),
  (0x01853f83, load 31 24),
  (0x01fefeb3, alu 29 29 31 .AND),
  (0x01fe7e33, alu 28 28 31 .AND),
  (0x01de0e33, alu 28 28 29 .ADD),
  (0x01c30333, alu 6 6 28 .ADD),
  (0x00030e13, addi 28 6 0),
  (0x020e5e13, shift 28 28 32 .SRLI),
  (0x01c30333, alu 6 6 28 .ADD),
  (0x00030e13, addi 28 6 0),
  (0x010e5e13, shift 28 28 16 .SRLI),
  (0x01c30333, alu 6 6 28 .ADD),
  (0x03031313, shift 6 6 48 .SLLI),
  (0x03035313, shift 6 6 48 .SRLI),
  (0x03053e03, load 28 48),
  (0x406e0e33, alu 28 28 6 .SUB),
  (0x03fe5e13, shift 28 28 63 .SRLI),
  (0x02053e83, load 29 32),
  (0x03fede93, shift 29 29 63 .SRLI),
  (0x01de4e33, alu 28 28 29 .XOR),
  (0x02853f83, load 31 40),
  (0x01fe7e33, alu 28 28 31 .AND),
  (0x01de4e33, alu 28 28 29 .XOR),
  (0x000e0313, addi 6 28 0),
  (0x0065b023, store 6 0),
  (0x00000513, addi 10 0 0),
  (0x00008067, returnInst)]

/-- Fetch directly from the extracted artifact. The word and length proofs
below compare every aligned fetch with the corresponding modeled instruction. -/
def linkedImage (_ : Preset) : ByteArray := bytes0

theorem noRelocations : relocations0 = [] := by decide
theorem imageSize (p : Preset) : (linkedImage p).size = 1044 := by cases p <;> decide

def linkedByte (p : Preset) (i : Nat) : BitVec 8 := BitVec.ofNat 8 ((linkedImage p)[i]?.getD 0).toNat
abbrev half (p : Preset) (i : Nat) := halfAt (linkedByte p) i
abbrev word (p : Preset) (i : Nat) := Lantern.Proofs.RISCV64.Helpers.wordAt (linkedByte p) i
abbrev atIns (p : Preset) (i : Nat) := (program p)[i]!.2

private theorem checked0 (i : Fin 12) :
    word .mainnet (4 * (0 + i.val)) = (program .mainnet)[0 + i.val]!.1 ∧
    isRVC (half .mainnet (4 * (0 + i.val))) = false := by decide +revert

private theorem checked12 (i : Fin 12) :
    word .mainnet (4 * (12 + i.val)) = (program .mainnet)[12 + i.val]!.1 ∧
    isRVC (half .mainnet (4 * (12 + i.val))) = false := by decide +revert

private theorem checked24 (i : Fin 12) :
    word .mainnet (4 * (24 + i.val)) = (program .mainnet)[24 + i.val]!.1 ∧
    isRVC (half .mainnet (4 * (24 + i.val))) = false := by decide +revert

private theorem checked36 (i : Fin 12) :
    word .mainnet (4 * (36 + i.val)) = (program .mainnet)[36 + i.val]!.1 ∧
    isRVC (half .mainnet (4 * (36 + i.val))) = false := by decide +revert

private theorem checked48 (i : Fin 12) :
    word .mainnet (4 * (48 + i.val)) = (program .mainnet)[48 + i.val]!.1 ∧
    isRVC (half .mainnet (4 * (48 + i.val))) = false := by decide +revert

private theorem checked60 (i : Fin 12) :
    word .mainnet (4 * (60 + i.val)) = (program .mainnet)[60 + i.val]!.1 ∧
    isRVC (half .mainnet (4 * (60 + i.val))) = false := by decide +revert

private theorem checked72 (i : Fin 12) :
    word .mainnet (4 * (72 + i.val)) = (program .mainnet)[72 + i.val]!.1 ∧
    isRVC (half .mainnet (4 * (72 + i.val))) = false := by decide +revert

private theorem checked84 (i : Fin 12) :
    word .mainnet (4 * (84 + i.val)) = (program .mainnet)[84 + i.val]!.1 ∧
    isRVC (half .mainnet (4 * (84 + i.val))) = false := by decide +revert

private theorem checked96 (i : Fin 12) :
    word .mainnet (4 * (96 + i.val)) = (program .mainnet)[96 + i.val]!.1 ∧
    isRVC (half .mainnet (4 * (96 + i.val))) = false := by decide +revert

private theorem checked108 (i : Fin 12) :
    word .mainnet (4 * (108 + i.val)) = (program .mainnet)[108 + i.val]!.1 ∧
    isRVC (half .mainnet (4 * (108 + i.val))) = false := by decide +revert

private theorem checked120 (i : Fin 12) :
    word .mainnet (4 * (120 + i.val)) = (program .mainnet)[120 + i.val]!.1 ∧
    isRVC (half .mainnet (4 * (120 + i.val))) = false := by decide +revert

private theorem checked132 (i : Fin 12) :
    word .mainnet (4 * (132 + i.val)) = (program .mainnet)[132 + i.val]!.1 ∧
    isRVC (half .mainnet (4 * (132 + i.val))) = false := by decide +revert

private theorem checked144 (i : Fin 12) :
    word .mainnet (4 * (144 + i.val)) = (program .mainnet)[144 + i.val]!.1 ∧
    isRVC (half .mainnet (4 * (144 + i.val))) = false := by decide +revert

private theorem checked156 (i : Fin 12) :
    word .mainnet (4 * (156 + i.val)) = (program .mainnet)[156 + i.val]!.1 ∧
    isRVC (half .mainnet (4 * (156 + i.val))) = false := by decide +revert

private theorem checked168 (i : Fin 12) :
    word .mainnet (4 * (168 + i.val)) = (program .mainnet)[168 + i.val]!.1 ∧
    isRVC (half .mainnet (4 * (168 + i.val))) = false := by decide +revert

private theorem checked180 (i : Fin 12) :
    word .mainnet (4 * (180 + i.val)) = (program .mainnet)[180 + i.val]!.1 ∧
    isRVC (half .mainnet (4 * (180 + i.val))) = false := by decide +revert

private theorem checked192 (i : Fin 12) :
    word .mainnet (4 * (192 + i.val)) = (program .mainnet)[192 + i.val]!.1 ∧
    isRVC (half .mainnet (4 * (192 + i.val))) = false := by decide +revert

private theorem checked204 (i : Fin 12) :
    word .mainnet (4 * (204 + i.val)) = (program .mainnet)[204 + i.val]!.1 ∧
    isRVC (half .mainnet (4 * (204 + i.val))) = false := by decide +revert

private theorem checked216 (i : Fin 12) :
    word .mainnet (4 * (216 + i.val)) = (program .mainnet)[216 + i.val]!.1 ∧
    isRVC (half .mainnet (4 * (216 + i.val))) = false := by decide +revert

private theorem checked228 (i : Fin 12) :
    word .mainnet (4 * (228 + i.val)) = (program .mainnet)[228 + i.val]!.1 ∧
    isRVC (half .mainnet (4 * (228 + i.val))) = false := by decide +revert

private theorem checked240 (i : Fin 12) :
    word .mainnet (4 * (240 + i.val)) = (program .mainnet)[240 + i.val]!.1 ∧
    isRVC (half .mainnet (4 * (240 + i.val))) = false := by decide +revert

private theorem checked252 (i : Fin 9) :
    word .mainnet (4 * (252 + i.val)) = (program .mainnet)[252 + i.val]!.1 ∧
    isRVC (half .mainnet (4 * (252 + i.val))) = false := by decide +revert

private theorem checked (p : Preset) (i : Fin 261) :
    word p (4 * i.val) = (program p)[i.val]!.1 ∧ isRVC (half p (4 * i.val)) = false := by
  by_cases h12 : i.val < 12
  · have z := checked0 ⟨i.val - 0,by omega⟩
    change word .mainnet (4 * (0+(i.val - 0))) = (program .mainnet)[0+(i.val - 0)]!.1 ∧
      isRVC (half .mainnet (4 * (0+(i.val - 0)))) = false at z
    rw [show 0+(i.val - 0) = i.val by omega] at z
    exact z
  by_cases h24 : i.val < 24
  · have z := checked12 ⟨i.val - 12,by omega⟩
    change word .mainnet (4 * (12+(i.val - 12))) = (program .mainnet)[12+(i.val - 12)]!.1 ∧
      isRVC (half .mainnet (4 * (12+(i.val - 12)))) = false at z
    rw [show 12+(i.val - 12) = i.val by omega] at z
    exact z
  by_cases h36 : i.val < 36
  · have z := checked24 ⟨i.val - 24,by omega⟩
    change word .mainnet (4 * (24+(i.val - 24))) = (program .mainnet)[24+(i.val - 24)]!.1 ∧
      isRVC (half .mainnet (4 * (24+(i.val - 24)))) = false at z
    rw [show 24+(i.val - 24) = i.val by omega] at z
    exact z
  by_cases h48 : i.val < 48
  · have z := checked36 ⟨i.val - 36,by omega⟩
    change word .mainnet (4 * (36+(i.val - 36))) = (program .mainnet)[36+(i.val - 36)]!.1 ∧
      isRVC (half .mainnet (4 * (36+(i.val - 36)))) = false at z
    rw [show 36+(i.val - 36) = i.val by omega] at z
    exact z
  by_cases h60 : i.val < 60
  · have z := checked48 ⟨i.val - 48,by omega⟩
    change word .mainnet (4 * (48+(i.val - 48))) = (program .mainnet)[48+(i.val - 48)]!.1 ∧
      isRVC (half .mainnet (4 * (48+(i.val - 48)))) = false at z
    rw [show 48+(i.val - 48) = i.val by omega] at z
    exact z
  by_cases h72 : i.val < 72
  · have z := checked60 ⟨i.val - 60,by omega⟩
    change word .mainnet (4 * (60+(i.val - 60))) = (program .mainnet)[60+(i.val - 60)]!.1 ∧
      isRVC (half .mainnet (4 * (60+(i.val - 60)))) = false at z
    rw [show 60+(i.val - 60) = i.val by omega] at z
    exact z
  by_cases h84 : i.val < 84
  · have z := checked72 ⟨i.val - 72,by omega⟩
    change word .mainnet (4 * (72+(i.val - 72))) = (program .mainnet)[72+(i.val - 72)]!.1 ∧
      isRVC (half .mainnet (4 * (72+(i.val - 72)))) = false at z
    rw [show 72+(i.val - 72) = i.val by omega] at z
    exact z
  by_cases h96 : i.val < 96
  · have z := checked84 ⟨i.val - 84,by omega⟩
    change word .mainnet (4 * (84+(i.val - 84))) = (program .mainnet)[84+(i.val - 84)]!.1 ∧
      isRVC (half .mainnet (4 * (84+(i.val - 84)))) = false at z
    rw [show 84+(i.val - 84) = i.val by omega] at z
    exact z
  by_cases h108 : i.val < 108
  · have z := checked96 ⟨i.val - 96,by omega⟩
    change word .mainnet (4 * (96+(i.val - 96))) = (program .mainnet)[96+(i.val - 96)]!.1 ∧
      isRVC (half .mainnet (4 * (96+(i.val - 96)))) = false at z
    rw [show 96+(i.val - 96) = i.val by omega] at z
    exact z
  by_cases h120 : i.val < 120
  · have z := checked108 ⟨i.val - 108,by omega⟩
    change word .mainnet (4 * (108+(i.val - 108))) = (program .mainnet)[108+(i.val - 108)]!.1 ∧
      isRVC (half .mainnet (4 * (108+(i.val - 108)))) = false at z
    rw [show 108+(i.val - 108) = i.val by omega] at z
    exact z
  by_cases h132 : i.val < 132
  · have z := checked120 ⟨i.val - 120,by omega⟩
    change word .mainnet (4 * (120+(i.val - 120))) = (program .mainnet)[120+(i.val - 120)]!.1 ∧
      isRVC (half .mainnet (4 * (120+(i.val - 120)))) = false at z
    rw [show 120+(i.val - 120) = i.val by omega] at z
    exact z
  by_cases h144 : i.val < 144
  · have z := checked132 ⟨i.val - 132,by omega⟩
    change word .mainnet (4 * (132+(i.val - 132))) = (program .mainnet)[132+(i.val - 132)]!.1 ∧
      isRVC (half .mainnet (4 * (132+(i.val - 132)))) = false at z
    rw [show 132+(i.val - 132) = i.val by omega] at z
    exact z
  by_cases h156 : i.val < 156
  · have z := checked144 ⟨i.val - 144,by omega⟩
    change word .mainnet (4 * (144+(i.val - 144))) = (program .mainnet)[144+(i.val - 144)]!.1 ∧
      isRVC (half .mainnet (4 * (144+(i.val - 144)))) = false at z
    rw [show 144+(i.val - 144) = i.val by omega] at z
    exact z
  by_cases h168 : i.val < 168
  · have z := checked156 ⟨i.val - 156,by omega⟩
    change word .mainnet (4 * (156+(i.val - 156))) = (program .mainnet)[156+(i.val - 156)]!.1 ∧
      isRVC (half .mainnet (4 * (156+(i.val - 156)))) = false at z
    rw [show 156+(i.val - 156) = i.val by omega] at z
    exact z
  by_cases h180 : i.val < 180
  · have z := checked168 ⟨i.val - 168,by omega⟩
    change word .mainnet (4 * (168+(i.val - 168))) = (program .mainnet)[168+(i.val - 168)]!.1 ∧
      isRVC (half .mainnet (4 * (168+(i.val - 168)))) = false at z
    rw [show 168+(i.val - 168) = i.val by omega] at z
    exact z
  by_cases h192 : i.val < 192
  · have z := checked180 ⟨i.val - 180,by omega⟩
    change word .mainnet (4 * (180+(i.val - 180))) = (program .mainnet)[180+(i.val - 180)]!.1 ∧
      isRVC (half .mainnet (4 * (180+(i.val - 180)))) = false at z
    rw [show 180+(i.val - 180) = i.val by omega] at z
    exact z
  by_cases h204 : i.val < 204
  · have z := checked192 ⟨i.val - 192,by omega⟩
    change word .mainnet (4 * (192+(i.val - 192))) = (program .mainnet)[192+(i.val - 192)]!.1 ∧
      isRVC (half .mainnet (4 * (192+(i.val - 192)))) = false at z
    rw [show 192+(i.val - 192) = i.val by omega] at z
    exact z
  by_cases h216 : i.val < 216
  · have z := checked204 ⟨i.val - 204,by omega⟩
    change word .mainnet (4 * (204+(i.val - 204))) = (program .mainnet)[204+(i.val - 204)]!.1 ∧
      isRVC (half .mainnet (4 * (204+(i.val - 204)))) = false at z
    rw [show 204+(i.val - 204) = i.val by omega] at z
    exact z
  by_cases h228 : i.val < 228
  · have z := checked216 ⟨i.val - 216,by omega⟩
    change word .mainnet (4 * (216+(i.val - 216))) = (program .mainnet)[216+(i.val - 216)]!.1 ∧
      isRVC (half .mainnet (4 * (216+(i.val - 216)))) = false at z
    rw [show 216+(i.val - 216) = i.val by omega] at z
    exact z
  by_cases h240 : i.val < 240
  · have z := checked228 ⟨i.val - 228,by omega⟩
    change word .mainnet (4 * (228+(i.val - 228))) = (program .mainnet)[228+(i.val - 228)]!.1 ∧
      isRVC (half .mainnet (4 * (228+(i.val - 228)))) = false at z
    rw [show 228+(i.val - 228) = i.val by omega] at z
    exact z
  by_cases h252 : i.val < 252
  · have z := checked240 ⟨i.val - 240,by omega⟩
    change word .mainnet (4 * (240+(i.val - 240))) = (program .mainnet)[240+(i.val - 240)]!.1 ∧
      isRVC (half .mainnet (4 * (240+(i.val - 240)))) = false at z
    rw [show 240+(i.val - 240) = i.val by omega] at z
    exact z
  by_cases h261 : i.val < 261
  · have z := checked252 ⟨i.val - 252,by omega⟩
    change word .mainnet (4 * (252+(i.val - 252))) = (program .mainnet)[252+(i.val - 252)]!.1 ∧
      isRVC (half .mainnet (4 * (252+(i.val - 252)))) = false at z
    rw [show 252+(i.val - 252) = i.val by omega] at z
    exact z
  omega

theorem wordEncoding (p : Preset) (i : Fin 261) :
    word p (4 * i.val) = (program p)[i.val]!.1 := (checked p i).1

theorem notCompressed (p : Preset) (i : Fin 261) :
    isRVC (half p (4 * i.val)) = false := (checked p i).2

def addiCpu (s : CPU) (rd rs : Reg) (v : BitVec 12) : CPU :=
  cpuPut (cpuAdvance s 4) rd (s.reg rs + v.signExtend 64)
def aluCpu (s : CPU) (rd : Reg) (v : Addr) : CPU := cpuPut (cpuAdvance s 4) rd v
def branchCpu (s : CPU) {p : Prop} [Decidable p] (imm : BitVec 13) : CPU :=
  {s with pc := if p then s.pc + imm.signExtend 64 else (cpuAdvance s 4).pc}
def cpuStep (s : CPU) : instruction → CPU
  | .Make_instruction_L (.LOAD (off, .Regidx src, .Regidx dst, false, 8)) =>
      aluCpu s dst (read64Mem s.mem (s.reg src + off.signExtend 64))
  | .Make_instruction_S (.STORE (off, .Regidx src, .Regidx dst, 8)) =>
      {cpuAdvance s 4 with mem := store64Mem s.mem (s.reg dst + off.signExtend 64) (s.reg src)}
  | .Make_instruction_I (.ITYPE (v, .Regidx rs, .Regidx rd, .ADDI)) =>
      addiCpu s rd rs v
  | .Make_instruction_R (.RTYPE (.Regidx rhs, .Regidx src, .Regidx dst, .ADD)) =>
      aluCpu s dst (s.reg src + s.reg rhs)
  | .Make_instruction_R (.RTYPE (.Regidx rhs, .Regidx src, .Regidx dst, .SUB)) =>
      aluCpu s dst (s.reg src - s.reg rhs)
  | .Make_instruction_R (.RTYPE (.Regidx rhs, .Regidx src, .Regidx dst, .AND)) =>
      aluCpu s dst (s.reg src &&& s.reg rhs)
  | .Make_instruction_R (.RTYPE (.Regidx rhs, .Regidx src, .Regidx dst, .XOR)) =>
      aluCpu s dst (s.reg src ^^^ s.reg rhs)
  | .Make_instruction_R (.RTYPE (.Regidx rhs, .Regidx src, .Regidx dst, .SRL)) =>
      aluCpu s dst (s.reg src >>> ((s.reg rhs).toNat % 64))
  | .Make_instruction_R (.RTYPE (.Regidx rhs, .Regidx src, .Regidx dst, .SLL)) =>
      aluCpu s dst (s.reg src <<< ((s.reg rhs).toNat % 64))
  | .Make_instruction_S (.SHIFTIOP (imm, .Regidx src, .Regidx dst, .SLLI)) =>
      aluCpu s dst (s.reg src <<< imm.toNat)
  | .Make_instruction_S (.SHIFTIOP (imm, .Regidx src, .Regidx dst, .SRLI)) =>
      aluCpu s dst (s.reg src >>> imm.toNat)
  | .Make_instruction_B (.BTYPE (v, .Regidx rhs, .Regidx lhs, .BEQ)) =>
      branchCpu s (p := s.reg lhs = s.reg rhs) v
  | .Make_instruction_B (.BTYPE (v, .Regidx rhs, .Regidx lhs, .BNE)) =>
      branchCpu s (p := s.reg lhs ≠ s.reg rhs) v
  | .Make_instruction_B (.BTYPE (v, .Regidx rhs, .Regidx lhs, .BLTU)) =>
      branchCpu s (p := (s.reg lhs).toNat < (s.reg rhs).toNat) v
  | .Make_instruction_B (.BTYPE (v, .Regidx rhs, .Regidx lhs, .BGEU)) =>
      branchCpu s (p := (s.reg rhs).toNat ≤ (s.reg lhs).toNat) v
  | .Make_instruction_J (.JALR (0, .Regidx 1, .Regidx 0)) => {s with pc := s.reg 1 &&& ~~~(1#64)}
  | _ => s

def accesses (s : CPU) : instruction → List DataAccess
  | .Make_instruction_L (.LOAD (off, .Regidx src, _, false, 8)) =>
      [⟨false, s.reg src + off.signExtend 64, 8⟩]
  | .Make_instruction_S (.STORE (off, _, .Regidx dst, 8)) =>
      [⟨true, s.reg dst + off.signExtend 64, 8⟩]
  | _ => []

abbrev SailWalk := GenericSailWalk isRetIns accesses cpuStep

structure Placed (p : Preset) (canRead : Addr → Nat → Bool) (base : Addr) (mem : Lantern.Reference.Memory) : Prop where
  window : RAMWindow base 1044
  aligned : base.toNat % 2 = 0
  loaded : ∀ i < 1044, mem (base + addr i) = linkedByte p i
  mapped : ∀ q, Within base.toNat 1044 q → canRead q 1 = true

structure Match (e : Env) (p : Preset) : Prop where
  size : e.textBytes = 1044
  entryOffset : e.entryOffset = 0
  view : e.view = StateAgrees e.canRead e.sail e.cpu
  board : e.board = ScalarBoard e.sail
  placed : e.placed = Placed p e.canRead e.base e.cpu.mem
  imageRead : e.imageRead = (∀ q, Within e.base.toNat 1044 q → e.canRead q 1 = true)
  readableRAM : ∀ q, e.canRead q 1 = true → RAMWindow q 1
  execRun : e.execRun = SailWalk e.canRead

def admitted (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Prop :=
  Match e a.preset ∧ Admissible (argsList a) 0 (readable m a) (writable m a) e m ∧
  RAMWindow (addr a.view) 184 ∧ RAMWindow (addr a.out) 8

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := Final
  admissible := admitted
  stack := stack
  exec := Exec
  returned e f := Returned e f ∧ SystemRegistersAgree e.sail f.sail
  samePublic := SamePublic

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 261

end Lantern.Proofs.RISCV64.lantern_payload_vote

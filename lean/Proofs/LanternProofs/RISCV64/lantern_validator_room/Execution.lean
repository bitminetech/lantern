import LanternReference.ValidatorRoom
import LanternModels.RISCV64.lantern_validator_roomImage
import LanternProofs.RISCV64.lantern_node_pending.Decode
import LanternProofs.StoreSlotDivision

noncomputable section

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

namespace Lantern.Proofs.RISCV64.lantern_validator_room

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64 Lantern.Models.RISCV64.lantern_validator_room
open Lantern.Reference Lantern.Reference.ValidatorRoom Lantern.Models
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
  (0x00053e83, load 29 0),
  (0x01053e03, load 28 16),
  (0x41de0e33, alu 28 28 29 .SUB),
  (0x007e5e13, shift 28 28 7 .SRLI),
  (0x00853e83, load 29 8),
  (0x41de0e33, alu 28 28 29 .SUB),
  (0x000e0313, addi 6 28 0),
  (0x01853e83, load 29 24),
  (0x02853e03, load 28 40),
  (0x41de0e33, alu 28 28 29 .SUB),
  (0x003e5e13, shift 28 28 3 .SRLI),
  (0x02053e83, load 29 32),
  (0x41de0e33, alu 28 28 29 .SUB),
  (0x00030e93, addi 29 6 0),
  (0x41ce8eb3, alu 29 29 28 .SUB),
  (0x01de6e33, alu 28 28 29 .OR),
  (0x03fe5e13, shift 28 28 63 .SRLI),
  (0xfffe0e13, addi 28 28 (-1)),
  (0x01cefeb3, alu 29 29 28 .AND),
  (0x41d30333, alu 6 6 29 .SUB),
  (0x03053e83, load 29 48),
  (0x04053e03, load 28 64),
  (0x41de0e33, alu 28 28 29 .SUB),
  (0x03853e83, load 29 56),
  (0x41de0e33, alu 28 28 29 .SUB),
  (0x00030e93, addi 29 6 0),
  (0x41ce8eb3, alu 29 29 28 .SUB),
  (0x01de6e33, alu 28 28 29 .OR),
  (0x03fe5e13, shift 28 28 63 .SRLI),
  (0xfffe0e13, addi 28 28 (-1)),
  (0x01cefeb3, alu 29 29 28 .AND),
  (0x41d30333, alu 6 6 29 .SUB),
  (0x04853e83, load 29 72),
  (0x05853e03, load 28 88),
  (0x41de0e33, alu 28 28 29 .SUB),
  (0x05053e83, load 29 80),
  (0x41de0e33, alu 28 28 29 .SUB),
  (0x00030e93, addi 29 6 0),
  (0x41ce8eb3, alu 29 29 28 .SUB),
  (0x01de6e33, alu 28 28 29 .OR),
  (0x03fe5e13, shift 28 28 63 .SRLI),
  (0xfffe0e13, addi 28 28 (-1)),
  (0x01cefeb3, alu 29 29 28 .AND),
  (0x41d30333, alu 6 6 29 .SUB),
  (0x06053e83, load 29 96),
  (0x07053e03, load 28 112),
  (0x41de0e33, alu 28 28 29 .SUB),
  (0x003e5e13, shift 28 28 3 .SRLI),
  (0x06853e83, load 29 104),
  (0x41de0e33, alu 28 28 29 .SUB),
  (0x00030e93, addi 29 6 0),
  (0x41ce8eb3, alu 29 29 28 .SUB),
  (0x01de6e33, alu 28 28 29 .OR),
  (0x03fe5e13, shift 28 28 63 .SRLI),
  (0xfffe0e13, addi 28 28 (-1)),
  (0x01cefeb3, alu 29 29 28 .AND),
  (0x41d30333, alu 6 6 29 .SUB),
  (0x0065b023, store 6 0),
  (0x00000513, addi 10 0 0),
  (0x00008067, returnInst)]

def linkedImage (p : Preset) : ByteArray :=
  ByteArray.mk (((program p).toList.flatMap fun row => (Encoding.base row.1).bytes).toArray)

theorem objectEncoding (p : Preset) : bytes0 = linkedImage p := by
  cases p <;> decide
theorem noRelocations : relocations0 = [] := by decide
theorem imageSize (p : Preset) : (linkedImage p).size = 240 := by cases p <;> decide

def linkedByte (p : Preset) (i : Nat) : BitVec 8 := BitVec.ofNat 8 ((linkedImage p)[i]?.getD 0).toNat
abbrev half (p : Preset) (i : Nat) := halfAt (linkedByte p) i
abbrev word (p : Preset) (i : Nat) := Lantern.Proofs.RISCV64.Helpers.wordAt (linkedByte p) i
abbrev atIns (p : Preset) (i : Nat) := (program p)[i]!.2

set_option maxHeartbeats 5000000 in
theorem wordEncoding (p : Preset) (i : Fin 60) :
    word p (4 * (i.val : Nat)) = (program p)[i.val]!.1 := by cases p <;> decide +revert
set_option maxHeartbeats 5000000 in
theorem notCompressed (p : Preset) (i : Fin 60) :
    isRVC (half p (4 * (i.val : Nat))) = false := by cases p <;> decide +revert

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
  | .Make_instruction_R (.RTYPE (.Regidx rhs, .Regidx src, .Regidx dst, .OR)) =>
      aluCpu s dst (s.reg src ||| s.reg rhs)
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
  window : RAMWindow base 240
  aligned : base.toNat % 2 = 0
  loaded : ∀ i < 240, mem (base + addr i) = linkedByte p i
  mapped : ∀ q, Within base.toNat 240 q → canRead q 1 = true

structure Match (e : Env) (p : Preset) : Prop where
  size : e.textBytes = 240
  entryOffset : e.entryOffset = 0
  view : e.view = StateAgrees e.canRead e.sail e.cpu
  board : e.board = ScalarBoard e.sail
  placed : e.placed = Placed p e.canRead e.base e.cpu.mem
  imageRead : e.imageRead = (∀ q, Within e.base.toNat 240 q → e.canRead q 1 = true)
  readableRAM : ∀ q, e.canRead q 1 = true → RAMWindow q 1
  execRun : e.execRun = SailWalk e.canRead

def admitted (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Prop :=
  Match e a.preset ∧ Admissible (argsList a) 0 (readable m a) (writable m a) e m ∧
  RAMWindow (addr a.view) 120 ∧ RAMWindow (addr a.out) 8

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := Final
  admissible := admitted
  stack := stack
  exec := Exec
  returned e f := Returned e f ∧ SystemRegistersAgree e.sail f.sail
  samePublic := SamePublic

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 60

end Lantern.Proofs.RISCV64.lantern_validator_room

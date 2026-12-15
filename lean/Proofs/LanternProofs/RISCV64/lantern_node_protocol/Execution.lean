import LanternReference.NodeProtocol
import LanternModels.RISCV64.lantern_node_protocolImage
import LanternProofs.RISCV64.lantern_node_pending.Decode
import LanternProofs.StoreSlotDivision

noncomputable section

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

namespace Lantern.Proofs.RISCV64.lantern_node_protocol

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64 Lantern.Models.RISCV64.lantern_node_protocol
open Lantern.Reference Lantern.Reference.NodeProtocol Lantern.Models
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
  (0x00053303, load 6 0),
  (0x01500f93, addi 31 0 21),
  (0x406f8fb3, alu 31 31 6 .SUB),
  (0x006fefb3, alu 31 31 6 .OR),
  (0x03ffdf93, shift 31 31 63 .SRLI),
  (0x00100e93, addi 29 0 1),
  (0x41df8fb3, alu 31 31 29 .SUB),
  (0x01f37333, alu 6 6 31 .AND),
  (0x00030e13, addi 28 6 0),
  (0x001e0e13, addi 28 28 1),
  (0x00000e93, addi 29 0 0),
  (0x406e8eb3, alu 29 29 6 .SUB),
  (0x03fede93, shift 29 29 63 .SRLI),
  (0x41de0e33, alu 28 28 29 .SUB),
  (0x00300e93, addi 29 0 3),
  (0x406e8eb3, alu 29 29 6 .SUB),
  (0x03fede93, shift 29 29 63 .SRLI),
  (0x41de0e33, alu 28 28 29 .SUB),
  (0x00500e93, addi 29 0 5),
  (0x406e8eb3, alu 29 29 6 .SUB),
  (0x03fede93, shift 29 29 63 .SRLI),
  (0x41de0e33, alu 28 28 29 .SUB),
  (0x00800e93, addi 29 0 8),
  (0x406e8eb3, alu 29 29 6 .SUB),
  (0x03fede93, shift 29 29 63 .SRLI),
  (0x41de0e33, alu 28 28 29 .SUB),
  (0x00900e93, addi 29 0 9),
  (0x406e8eb3, alu 29 29 6 .SUB),
  (0x03fede93, shift 29 29 63 .SRLI),
  (0x41de0e33, alu 28 28 29 .SUB),
  (0x01fe7e33, alu 28 28 31 .AND),
  (0x00030e93, addi 29 6 0),
  (0x001e9e93, shift 29 29 1 .SLLI),
  (0x24100f13, addi 30 0 577),
  (0x00cf1f13, shift 30 30 12 .SLLI),
  (0x07ff0f13, addi 30 30 127),
  (0x07ff0f13, addi 30 30 127),
  (0x006f0f13, addi 30 30 6),
  (0x01df5f33, alu 30 30 29 .SRL),
  (0x00300e93, addi 29 0 3),
  (0x01df7f33, alu 30 30 29 .AND),
  (0x001f0f13, addi 30 30 1),
  (0x01ff7f33, alu 30 30 31 .AND),
  (0x000f0393, addi 7 30 0),
  (0x01c5b023, store 28 0),
  (0x0075b423, store 7 8),
  (0x00000513, addi 10 0 0),
  (0x00008067, returnInst)]

def linkedImage (p : Preset) : ByteArray :=
  ByteArray.mk (((program p).toList.flatMap fun row => (Encoding.base row.1).bytes).toArray)

theorem objectEncoding (p : Preset) : bytes0 = linkedImage p := by
  cases p <;> decide
theorem noRelocations : relocations0 = [] := by decide
theorem imageSize (p : Preset) : (linkedImage p).size = 192 := by cases p <;> decide

def linkedByte (p : Preset) (i : Nat) : BitVec 8 := BitVec.ofNat 8 ((linkedImage p)[i]?.getD 0).toNat
abbrev half (p : Preset) (i : Nat) := halfAt (linkedByte p) i
abbrev word (p : Preset) (i : Nat) := Lantern.Proofs.RISCV64.Helpers.wordAt (linkedByte p) i
abbrev atIns (p : Preset) (i : Nat) := (program p)[i]!.2

set_option maxHeartbeats 5000000 in
theorem wordEncoding (p : Preset) (i : Fin 48) :
    word p (4 * (i.val : Nat)) = (program p)[i.val]!.1 := by cases p <;> decide +revert
set_option maxHeartbeats 5000000 in
theorem notCompressed (p : Preset) (i : Fin 48) :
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
  window : RAMWindow base 192
  aligned : base.toNat % 2 = 0
  loaded : ∀ i < 192, mem (base + addr i) = linkedByte p i
  mapped : ∀ q, Within base.toNat 192 q → canRead q 1 = true

structure Match (e : Env) (p : Preset) : Prop where
  size : e.textBytes = 192
  entryOffset : e.entryOffset = 0
  view : e.view = StateAgrees e.canRead e.sail e.cpu
  board : e.board = ScalarBoard e.sail
  placed : e.placed = Placed p e.canRead e.base e.cpu.mem
  imageRead : e.imageRead = (∀ q, Within e.base.toNat 192 q → e.canRead q 1 = true)
  readableRAM : ∀ q, e.canRead q 1 = true → RAMWindow q 1
  execRun : e.execRun = SailWalk e.canRead

def admitted (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Prop :=
  Match e a.preset ∧ Admissible (argsList a) 0 (readable m a) (writable m a) e m ∧
  RAMWindow (addr a.view) 8 ∧ RAMWindow (addr a.out) 16

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := Final
  admissible := admitted
  stack := stack
  exec := Exec
  returned e f := Returned e f ∧ SystemRegistersAgree e.sail f.sail
  samePublic := SamePublic

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 48

end Lantern.Proofs.RISCV64.lantern_node_protocol

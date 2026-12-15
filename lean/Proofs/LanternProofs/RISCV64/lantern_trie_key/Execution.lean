import LanternReference.TrieKey
import LanternModels.RISCV64.lantern_trie_keyImage
import LanternProofs.RISCV64.lantern_node_pending.Decode
import LanternProofs.StoreSlotDivision

noncomputable section

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

namespace Lantern.Proofs.RISCV64.lantern_trie_key

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64 Lantern.Models.RISCV64.lantern_trie_key
open Lantern.Reference Lantern.Reference.TrieKey Lantern.Models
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
  (0x00853e03, load 28 8),
  (0x00030393, addi 7 6 0),
  (0x00138393, addi 7 7 1),
  (0x00038e93, addi 29 7 0),
  (0x41c383b3, alu 7 7 28 .SUB),
  (0x41de0e33, alu 28 28 29 .SUB),
  (0x03f3d393, shift 7 7 63 .SRLI),
  (0x03fe5e13, shift 28 28 63 .SRLI),
  (0x00730333, alu 6 6 7 .ADD),
  (0x00000f13, addi 30 0 0),
  (0x407f0f33, alu 30 30 7 .SUB),
  (0x41cf0f33, alu 30 30 28 .SUB),
  (0x01e37333, alu 6 6 30 .AND),
  (0x07f00e13, addi 28 0 127),
  (0x406e0e33, alu 28 28 6 .SUB),
  (0x03fe5e13, shift 28 28 63 .SRLI),
  (0x000e0393, addi 7 28 0),
  (0x00338393, addi 7 7 3),
  (0x00030f13, addi 30 6 0),
  (0xffff0f13, addi 30 30 (-1)),
  (0x03ff5f13, shift 30 30 63 .SRLI),
  (0x01ee0e33, alu 28 28 30 .ADD),
  (0x007e1e13, shift 28 28 7 .SLLI),
  (0x00030f13, addi 30 6 0),
  (0x008f5f13, shift 30 30 8 .SRLI),
  (0xffff0f13, addi 30 30 (-1)),
  (0x03ff5f13, shift 30 30 63 .SRLI),
  (0x41e383b3, alu 7 7 30 .SUB),
  (0x00030f13, addi 30 6 0),
  (0x010f5f13, shift 30 30 16 .SRLI),
  (0xffff0f13, addi 30 30 (-1)),
  (0x03ff5f13, shift 30 30 63 .SRLI),
  (0x41e383b3, alu 7 7 30 .SUB),
  (0x00030f13, addi 30 6 0),
  (0x018f5f13, shift 30 30 24 .SRLI),
  (0xffff0f13, addi 30 30 (-1)),
  (0x03ff5f13, shift 30 30 63 .SRLI),
  (0x41e383b3, alu 7 7 30 .SUB),
  (0x007e0e33, alu 28 28 7 .ADD),
  (0x038e1e13, shift 28 28 56 .SLLI),
  (0x00038f13, addi 30 7 0),
  (0x003f1f13, shift 30 30 3 .SLLI),
  (0x03800e93, addi 29 0 56),
  (0x41ee8eb3, alu 29 29 30 .SUB),
  (0x00030f13, addi 30 6 0),
  (0x01df1f33, alu 30 30 29 .SLL),
  (0x01ee6e33, alu 28 28 30 .OR),
  (0x00138393, addi 7 7 1),
  (0x007383b3, alu 7 7 7 .ADD),
  (0x01c5b023, store 28 0),
  (0x0075b423, store 7 8),
  (0x0065b823, store 6 16),
  (0x00000513, addi 10 0 0),
  (0x00008067, returnInst)]

def linkedImage (p : Preset) : ByteArray :=
  ByteArray.mk (((program p).toList.flatMap fun row => (Encoding.base row.1).bytes).toArray)

theorem objectEncoding (p : Preset) : bytes0 = linkedImage p := by
  cases p <;> decide
theorem noRelocations : relocations0 = [] := by decide
theorem imageSize (p : Preset) : (linkedImage p).size = 220 := by cases p <;> decide

def linkedByte (p : Preset) (i : Nat) : BitVec 8 := BitVec.ofNat 8 ((linkedImage p)[i]?.getD 0).toNat
abbrev half (p : Preset) (i : Nat) := halfAt (linkedByte p) i
abbrev word (p : Preset) (i : Nat) := Lantern.Proofs.RISCV64.Helpers.wordAt (linkedByte p) i
abbrev atIns (p : Preset) (i : Nat) := (program p)[i]!.2

set_option maxHeartbeats 5000000 in
theorem wordEncoding (p : Preset) (i : Fin 55) :
    word p (4 * (i.val : Nat)) = (program p)[i.val]!.1 := by cases p <;> decide +revert
set_option maxHeartbeats 5000000 in
theorem notCompressed (p : Preset) (i : Fin 55) :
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
  window : RAMWindow base 220
  aligned : base.toNat % 2 = 0
  loaded : ∀ i < 220, mem (base + addr i) = linkedByte p i
  mapped : ∀ q, Within base.toNat 220 q → canRead q 1 = true

structure Match (e : Env) (p : Preset) : Prop where
  size : e.textBytes = 220
  entryOffset : e.entryOffset = 0
  view : e.view = StateAgrees e.canRead e.sail e.cpu
  board : e.board = ScalarBoard e.sail
  placed : e.placed = Placed p e.canRead e.base e.cpu.mem
  imageRead : e.imageRead = (∀ q, Within e.base.toNat 220 q → e.canRead q 1 = true)
  readableRAM : ∀ q, e.canRead q 1 = true → RAMWindow q 1
  execRun : e.execRun = SailWalk e.canRead

def admitted (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Prop :=
  Match e a.preset ∧ Admissible (argsList a) 0 (readable m a) (writable m a) e m ∧
  RAMWindow (addr a.view) 16 ∧ RAMWindow (addr a.out) 24

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := Final
  admissible := admitted
  stack := stack
  exec := Exec
  returned e f := Returned e f ∧ SystemRegistersAgree e.sail f.sail
  samePublic := SamePublic

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 55

end Lantern.Proofs.RISCV64.lantern_trie_key

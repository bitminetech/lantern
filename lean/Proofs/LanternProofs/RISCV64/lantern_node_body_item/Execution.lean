import LanternReference.NodeBodyItem
import LanternModels.RISCV64.lantern_node_body_itemImage
import LanternProofs.RISCV64.lantern_node_pending.Decode
import LanternProofs.StoreSlotDivision

noncomputable section

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000

namespace Lantern.Proofs.RISCV64.lantern_node_body_item

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64 Lantern.Models.RISCV64.lantern_node_body_item
open Lantern.Reference Lantern.Reference.NodeBodyItem Lantern.Models
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Proofs.RISCV64.lantern_node_pending (Encoding addi)

abbrev load (dst : Reg) (imm : BitVec 12) : instruction :=
  .Make_instruction_L (.LOAD (imm, .Regidx 10, .Regidx dst, false, 8))
abbrev store (src : Reg) (off : BitVec 12) : instruction := .Make_instruction_S (.STORE (off, .Regidx src, .Regidx 12, 8))
abbrev alu (dst src rhs : Reg) (op : rop) : instruction :=
  .Make_instruction_R (.RTYPE (.Regidx rhs, .Regidx src, .Regidx dst, op))
abbrev shift (dst src : Reg) (imm : BitVec 6) (op : sop) : instruction :=
  .Make_instruction_S (.SHIFTIOP (imm, .Regidx src, .Regidx dst, op))
abbrev branch (x y : Reg) (imm : BitVec 13) (op : bop) : instruction :=
  .Make_instruction_B (.BTYPE (imm, .Regidx y, .Regidx x, op))
abbrev returnInst : instruction := .Make_instruction_J (.JALR (0, .Regidx 1, .Regidx 0))


abbrev lwu (dst src : Reg) (v : BitVec 12) : instruction :=
  .Make_instruction_L (.LOAD (v, .Regidx src, .Regidx dst, true, 4))
abbrev lbu (dst src : Reg) (v : BitVec 12) : instruction :=
  .Make_instruction_L (.LOAD (v, .Regidx src, .Regidx dst, true, 1))

abbrev queryWord (dst : Reg) (imm : BitVec 12) : instruction :=
  .Make_instruction_L (.LOAD (imm, .Regidx 11, .Regidx dst, false, 8))

def program (_ : Preset) : Array (BitVec 32 × instruction) := #[
  (0x01053283,load 5 16),
  (0x00853303,load 6 8),
  (0x0b800393,addi 7 0 184),
  (0x1a72ec63,branch 5 7 440 .BLTU),
  (0x00650e33,alu 28 10 6 .ADD),
  (0x000e6383,lwu 7 28 0),
  (0x1a72e663,branch 5 7 428 .BLTU),
  (0x407282b3,alu 5 5 7 .SUB),
  (0x05800e13,addi 28 0 88),
  (0x1bc2e063,branch 5 28 416 .BLTU),
  (0x00730333,alu 6 6 7 .ADD),
  (0x00650e33,alu 28 10 6 .ADD),
  (0x050e4383,lbu 7 28 80),
  (0x051e4f83,lbu 31 28 81),
  (0x008f9f93,shift 31 31 8 .SLLI),
  (0x01f3e3b3,alu 7 7 31 .OR),
  (0x052e4f83,lbu 31 28 82),
  (0x010f9f93,shift 31 31 16 .SLLI),
  (0x01f3e3b3,alu 7 7 31 .OR),
  (0x053e4f83,lbu 31 28 83),
  (0x018f9f93,shift 31 31 24 .SLLI),
  (0x01f3e3b3,alu 7 7 31 .OR),
  (0x1672e663,branch 5 7 364 .BLTU),
  (0x00730333,alu 6 6 7 .ADD),
  (0x407282b3,alu 5 5 7 .SUB),
  (0x0d800e13,addi 28 0 216),
  (0x15c2ee63,branch 5 28 348 .BLTU),
  (0x0005be83,queryWord 29 0),
  (0x00650e33,alu 28 10 6 .ADD),
  (0x01de0e33,alu 28 28 29 .ADD),
  (0x0cce4f03,lbu 30 28 204),
  (0x0cde4f83,lbu 31 28 205),
  (0x008f9f93,shift 31 31 8 .SLLI),
  (0x01ff6f33,alu 30 30 31 .OR),
  (0x0cee4f83,lbu 31 28 206),
  (0x010f9f93,shift 31 31 16 .SLLI),
  (0x01ff6f33,alu 30 30 31 .OR),
  (0x0cfe4f83,lbu 31 28 207),
  (0x018f9f93,shift 31 31 24 .SLLI),
  (0x01ff6f33,alu 30 30 31 .OR),
  (0x0d0e4383,lbu 7 28 208),
  (0x0d1e4f83,lbu 31 28 209),
  (0x008f9f93,shift 31 31 8 .SLLI),
  (0x01f3e3b3,alu 7 7 31 .OR),
  (0x0d2e4f83,lbu 31 28 210),
  (0x010f9f93,shift 31 31 16 .SLLI),
  (0x01f3e3b3,alu 7 7 31 .OR),
  (0x0d3e4f83,lbu 31 28 211),
  (0x018f9f93,shift 31 31 24 .SLLI),
  (0x01f3e3b3,alu 7 7 31 .OR),
  (0x0fe3ee63,branch 7 30 252 .BLTU),
  (0x0e72ec63,branch 5 7 248 .BLTU),
  (0x41e382b3,alu 5 7 30 .SUB),
  (0x01e30333,alu 6 6 30 .ADD),
  (0x0c028663,branch 5 0 204 .BEQ),
  (0x00400393,addi 7 0 4),
  (0x0e72e263,branch 5 7 228 .BLTU),
  (0x00650e33,alu 28 10 6 .ADD),
  (0x000e4383,lbu 7 28 0),
  (0x001e4f83,lbu 31 28 1),
  (0x008f9f93,shift 31 31 8 .SLLI),
  (0x01f3e3b3,alu 7 7 31 .OR),
  (0x002e4f83,lbu 31 28 2),
  (0x010f9f93,shift 31 31 16 .SLLI),
  (0x01f3e3b3,alu 7 7 31 .OR),
  (0x003e4f83,lbu 31 28 3),
  (0x018f9f93,shift 31 31 24 .SLLI),
  (0x01f3e3b3,alu 7 7 31 .OR),
  (0x0a72ea63,branch 5 7 180 .BLTU),
  (0x0023df13,shift 30 7 2 .SRLI),
  (0x0a0f0663,branch 30 0 172 .BEQ),
  (0x002f1e93,shift 29 30 2 .SLLI),
  (0x0a7ee263,branch 29 7 164 .BLTU),
  (0x0085be83,queryWord 29 8),
  (0x09eef063,branch 29 30 128 .BGEU),
  (0x002e9393,shift 7 29 2 .SLLI),
  (0x007e0e33,alu 28 28 7 .ADD),
  (0x000e4383,lbu 7 28 0),
  (0x001e4f83,lbu 31 28 1),
  (0x008f9f93,shift 31 31 8 .SLLI),
  (0x01f3e3b3,alu 7 7 31 .OR),
  (0x002e4f83,lbu 31 28 2),
  (0x010f9f93,shift 31 31 16 .SLLI),
  (0x01f3e3b3,alu 7 7 31 .OR),
  (0x003e4f83,lbu 31 28 3),
  (0x018f9f93,shift 31 31 24 .SLLI),
  (0x01f3e3b3,alu 7 7 31 .OR),
  (0x001e8e93,addi 29 29 1),
  (0x00028693,addi 13 5 0),
  (0x03eef663,branch 29 30 44 .BGEU),
  (0x004e4683,lbu 13 28 4),
  (0x005e4f83,lbu 31 28 5),
  (0x008f9f93,shift 31 31 8 .SLLI),
  (0x01f6e6b3,alu 13 13 31 .OR),
  (0x006e4f83,lbu 31 28 6),
  (0x010f9f93,shift 31 31 16 .SLLI),
  (0x01f6e6b3,alu 13 13 31 .OR),
  (0x007e4f83,lbu 31 28 7),
  (0x018f9f93,shift 31 31 24 .SLLI),
  (0x01f6e6b3,alu 13 13 31 .OR),
  (0x0276ea63,branch 13 7 52 .BLTU),
  (0x02d2e863,branch 5 13 48 .BLTU),
  (0x00730333,alu 6 6 7 .ADD),
  (0x407682b3,alu 5 13 7 .SUB),
  (0x00000863,branch 0 0 16 .BEQ),
  (0x00000f13,addi 30 0 0),
  (0x00000313,addi 6 0 0),
  (0x00000293,addi 5 0 0),
  (0x01e63023,store 30 0),
  (0x00663423,store 6 8),
  (0x00563823,store 5 16),
  (0x00000513,addi 10 0 0),
  (0x00008067,returnInst),
  (0xfff00513,addi 10 0 4095),
  (0x00008067,returnInst)]

def linkedImage (p : Preset) : ByteArray :=
  ByteArray.mk (((program p).toList.flatMap fun row => (Encoding.base row.1).bytes).toArray)

def unrelocated (p : Preset) (i : Nat) : BitVec 32 :=
  match i with
  | 3 => 0x0072e063
  | 6 => 0x0072e063
  | 9 => 0x01c2e063
  | 22 => 0x0072e063
  | 26 => 0x01c2e063
  | 50 => 0x01e3e063
  | 51 => 0x0072e063
  | 54 => 0x00028063
  | 56 => 0x0072e063
  | 68 => 0x0072e063
  | 70 => 0x000f0063
  | 72 => 0x007ee063
  | 74 => 0x01eef063
  | 89 => 0x01eef063
  | 100 => 0x0076e063
  | 101 => 0x00d2e063
  | 104 => 0x00000063
  | _ => (program p)[i]!.1

theorem objectEncoding (p : Preset) : bytes0.data.toList =
    (List.range 115).flatMap (fun i => (Encoding.base (unrelocated p i)).bytes) := by cases p <;> decide
theorem branchRelocations : relocations0 =
    [⟨12,".local+0x1c4","R_RISCV_BRANCH"⟩,
     ⟨24,".local+0x1c4","R_RISCV_BRANCH"⟩,
     ⟨36,".local+0x1c4","R_RISCV_BRANCH"⟩,
     ⟨88,".local+0x1c4","R_RISCV_BRANCH"⟩,
     ⟨104,".local+0x1c4","R_RISCV_BRANCH"⟩,
     ⟨200,".local+0x1c4","R_RISCV_BRANCH"⟩,
     ⟨204,".local+0x1c4","R_RISCV_BRANCH"⟩,
     ⟨216,".local+0x1a4","R_RISCV_BRANCH"⟩,
     ⟨224,".local+0x1c4","R_RISCV_BRANCH"⟩,
     ⟨272,".local+0x1c4","R_RISCV_BRANCH"⟩,
     ⟨280,".local+0x1c4","R_RISCV_BRANCH"⟩,
     ⟨288,".local+0x1c4","R_RISCV_BRANCH"⟩,
     ⟨296,".local+0x1a8","R_RISCV_BRANCH"⟩,
     ⟨356,".local+0x190","R_RISCV_BRANCH"⟩,
     ⟨400,".local+0x1c4","R_RISCV_BRANCH"⟩,
     ⟨404,".local+0x1c4","R_RISCV_BRANCH"⟩,
     ⟨416,".local+0x1b0","R_RISCV_BRANCH"⟩] := by decide
theorem imageSize (p : Preset) : (linkedImage p).size = 460 := by cases p <;> decide

def linkedByte (p : Preset) (i : Nat) : BitVec 8 := BitVec.ofNat 8 ((linkedImage p)[i]?.getD 0).toNat
abbrev half (p : Preset) (i : Nat) := halfAt (linkedByte p) i
abbrev word (p : Preset) (i : Nat) := Lantern.Proofs.RISCV64.Helpers.wordAt (linkedByte p) i
abbrev atIns (p : Preset) (i : Nat) := (program p)[i]!.2

set_option maxHeartbeats 30000000 in
theorem wordEncoding (p : Preset) (i : Fin 115) :
    word p (4 * (i.val : Nat)) = (program p)[i.val]!.1 := by cases p <;> decide +revert
set_option maxHeartbeats 30000000 in
theorem notCompressed (p : Preset) (i : Fin 115) :
    isRVC (half p (4 * (i.val : Nat))) = false := by cases p <;> decide +revert

def addiCpu (s : CPU) (rd rs : Reg) (v : BitVec 12) : CPU :=
  cpuPut (cpuAdvance s 4) rd (s.reg rs + v.signExtend 64)
def aluCpu (s : CPU) (rd : Reg) (v : Addr) : CPU := cpuPut (cpuAdvance s 4) rd v
def branchCpu (s : CPU) {p : Prop} [Decidable p] (imm : BitVec 13) : CPU :=
  {s with pc := if p then s.pc + imm.signExtend 64 else (cpuAdvance s 4).pc}
def cpuStep (s : CPU) : instruction → CPU
  | .Make_instruction_L (.LOAD (off, .Regidx src, .Regidx dst, true, 4)) =>
      aluCpu s dst ((read32Mem s.mem (s.reg src + off.signExtend 64)).zeroExtend 64)
  | .Make_instruction_L (.LOAD (off, .Regidx src, .Regidx dst, true, 1)) =>
      aluCpu s dst ((s.mem (s.reg src + off.signExtend 64)).zeroExtend 64)
  | .Make_instruction_R (.RTYPE (.Regidx rhs, .Regidx src, .Regidx dst, .OR)) =>
      aluCpu s dst (s.reg src ||| s.reg rhs)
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
  | .Make_instruction_L (.LOAD (off, .Regidx src, _, true, 4)) =>
      [⟨false, s.reg src + off.signExtend 64, 4⟩]
  | .Make_instruction_L (.LOAD (off, .Regidx src, _, true, 1)) =>
      [⟨false, s.reg src + off.signExtend 64, 1⟩]
  | .Make_instruction_L (.LOAD (off, .Regidx src, _, false, 8)) =>
      [⟨false, s.reg src + off.signExtend 64, 8⟩]
  | .Make_instruction_S (.STORE (off, _, .Regidx dst, 8)) =>
      [⟨true, s.reg dst + off.signExtend 64, 8⟩]
  | _ => []

abbrev SailWalk := GenericSailWalk isRetIns accesses cpuStep

structure Placed (p : Preset) (canRead : Addr → Nat → Bool) (base : Addr) (mem : Lantern.Reference.Memory) : Prop where
  window : RAMWindow base 460
  aligned : base.toNat % 2 = 0
  loaded : ∀ i < 460, mem (base + addr i) = linkedByte p i
  mapped : ∀ q, Within base.toNat 460 q → canRead q 1 = true

structure Match (e : Env) (p : Preset) : Prop where
  size : e.textBytes = 460
  entryOffset : e.entryOffset = 0
  view : e.view = StateAgrees e.canRead e.sail e.cpu
  board : e.board = ScalarBoard e.sail
  placed : e.placed = Placed p e.canRead e.base e.cpu.mem
  imageRead : e.imageRead = (∀ q, Within e.base.toNat 460 q → e.canRead q 1 = true)
  readableRAM : ∀ q, e.canRead q 1 = true → RAMWindow q 1
  execRun : e.execRun = SailWalk e.canRead

def admitted (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Prop :=
  Match e a.preset ∧ Admissible (argsList a) 0 (readable m a) (writable m a) e m ∧
  RAMWindow (addr a.view) (size m a) ∧ RAMWindow (addr a.out) 24 ∧ RAMWindow (addr a.query) 16

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := Final
  admissible := admitted
  stack := stack
  exec := Exec
  returned e f := Returned e f ∧ SystemRegistersAgree e.sail f.sail
  samePublic := SamePublic

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 115

end Lantern.Proofs.RISCV64.lantern_node_body_item

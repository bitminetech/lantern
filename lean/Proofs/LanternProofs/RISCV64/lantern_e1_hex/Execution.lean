import LanternProofs.E1HexStores
import LanternModels.RISCV64.lantern_e1_hexImage
import LanternProofs.RISCV64.lantern_node_pending.Decode
import LanternProofs.StoreSlotDivision

noncomputable section

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

namespace Lantern.Proofs.RISCV64.lantern_e1_hex

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.E1Hex Lantern.Models
open Lantern.Proofs.E1Hex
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


abbrev storeByte (src : Reg) : instruction := .Make_instruction_S (.STORE (0,.Regidx src,.Regidx 28,1))

abbrev readByteInst : instruction := .Make_instruction_L (.LOAD (0, .Regidx 29, .Regidx 5, true, 1))

abbrev imm (rd rs : Reg) (v : BitVec 12) (op : iop) : instruction :=
  .Make_instruction_I (.ITYPE (v, .Regidx rs, .Regidx rd, op))

def program : Array (BitVec 32 × instruction) := #[
  (0x00053f03,load 30 0),
  (0x00058e93,addi 29 11 0),
  (0x00060e13,addi 28 12 0),
  (0x00a00393,addi 7 0 10),
  (0x040f0263,branch 30 0 68 .BEQ),
  (0x000ec283,readByteInst),
  (0x0042d313,shift 6 5 4 .SRLI),
  (0x00736463,branch 6 7 8 .BLTU),
  (0x02730313,addi 6 6 39),
  (0x03030313,addi 6 6 48),
  (0x006e0023,storeByte 6),
  (0x001e0e13,addi 28 28 1),
  (0x00f2f313,imm 6 5 15 .ANDI),
  (0x00736463,branch 6 7 8 .BLTU),
  (0x02730313,addi 6 6 39),
  (0x03030313,addi 6 6 48),
  (0x006e0023,storeByte 6),
  (0x001e0e13,addi 28 28 1),
  (0x001e8e93,addi 29 29 1),
  (0xffff0f13,addi 30 30 4095),
  (0xfc0f12e3,branch 30 0 8132 .BNE),
  (0x00000513,addi 10 0 0),
  (0x00008067,returnInst)]

def linkedImage : ByteArray :=
  ByteArray.mk (((program).toList.flatMap fun row => (Encoding.base row.1).bytes).toArray)

def unrelocated (i : Nat) : BitVec 32 :=
  match i with
  | 4 => 0x000f0063
  | 7 => 0x00736063
  | 13 => 0x00736063
  | 20 => 0x000f1063
  | _ => (program)[i]!.1

theorem objectEncoding :
    lantern_e1_hex.bytes0.data.toList =
    (List.range 23).flatMap (fun i => (Encoding.base (unrelocated i)).bytes) := by decide
theorem branchRelocations :
    lantern_e1_hex.relocations0 =
    [⟨16,".local+0x54","R_RISCV_BRANCH"⟩,
     ⟨28,".local+0x24","R_RISCV_BRANCH"⟩,
     ⟨52,".local+0x3c","R_RISCV_BRANCH"⟩,
     ⟨80,".local+0x14","R_RISCV_BRANCH"⟩] := by decide
theorem imageSize : (linkedImage).size = 92 := by decide

def linkedByte (i : Nat) : BitVec 8 := BitVec.ofNat 8 ((linkedImage)[i]?.getD 0).toNat
abbrev half (i : Nat) := halfAt (linkedByte) i
abbrev word (i : Nat) := Lantern.Proofs.RISCV64.Helpers.wordAt (linkedByte) i
abbrev atIns (i : Nat) := (program)[i]!.2

set_option maxHeartbeats 5000000 in
theorem wordEncoding (i : Fin 23) :
    word (4 * (i.val : Nat)) = (program)[i.val]!.1 := by decide +revert
set_option maxHeartbeats 5000000 in
theorem notCompressed (i : Fin 23) :
    isRVC (half (4 * (i.val : Nat))) = false := by decide +revert

def addiCpu (s : CPU) (rd rs : Reg) (v : BitVec 12) : CPU :=
  cpuPut (cpuAdvance s 4) rd (s.reg rs + v.signExtend 64)
def aluCpu (s : CPU) (rd : Reg) (v : Addr) : CPU := cpuPut (cpuAdvance s 4) rd v
def branchCpu (s : CPU) {p : Prop} [Decidable p] (imm : BitVec 13) : CPU :=
  {s with pc := if p then s.pc + imm.signExtend 64 else (cpuAdvance s 4).pc}
def cpuStep (s : CPU) : instruction → CPU
  | .Make_instruction_I (.ITYPE (v, .Regidx rs, .Regidx rd, .ANDI)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg rs &&& v.signExtend 64)
  | .Make_instruction_L (.LOAD (off, .Regidx src, .Regidx dst, true, 4)) =>
      aluCpu s dst ((read32Mem s.mem (s.reg src + off.signExtend 64)).zeroExtend 64)
  | .Make_instruction_L (.LOAD (off, .Regidx src, .Regidx dst, true, 1)) =>
      aluCpu s dst ((s.mem (s.reg src + off.signExtend 64)).zeroExtend 64)
  | .Make_instruction_R (.RTYPE (.Regidx rhs, .Regidx src, .Regidx dst, .OR)) =>
      aluCpu s dst (s.reg src ||| s.reg rhs)
  | .Make_instruction_L (.LOAD (off, .Regidx src, .Regidx dst, false, 8)) =>
      aluCpu s dst (read64Mem s.mem (s.reg src + off.signExtend 64))
  | .Make_instruction_S (.STORE (off, .Regidx src, .Regidx dst, 1)) =>
      {cpuAdvance s 4 with mem := writeMem1 s.mem (s.reg dst + off.signExtend 64) ((s.reg src).setWidth 8)}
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
  | .Make_instruction_S (.STORE (off, _, .Regidx dst, 1)) =>
      [⟨true, s.reg dst + off.signExtend 64, 1⟩]
  | .Make_instruction_S (.STORE (off, _, .Regidx dst, 8)) =>
      [⟨true, s.reg dst + off.signExtend 64, 8⟩]
  | _ => []

abbrev SailWalk := GenericSailWalk isRetIns accesses cpuStep

structure Placed (canRead : Addr → Nat → Bool) (base : Addr) (mem : Lantern.Reference.Memory) : Prop where
  window : RAMWindow base 92
  aligned : base.toNat % 2 = 0
  loaded : ∀ i < 92, mem (base + addr i) = linkedByte i
  mapped : ∀ q, Within base.toNat 92 q → canRead q 1 = true

structure Match (e : Env) : Prop where
  size : e.textBytes = 92
  entryOffset : e.entryOffset = 0
  view : e.view = StateAgrees e.canRead e.sail e.cpu
  board : e.board = ScalarBoard e.sail
  placed : e.placed = Placed e.canRead e.base e.cpu.mem
  imageRead : e.imageRead = (∀ q, Within e.base.toNat 92 q → e.canRead q 1 = true)
  readableRAM : ∀ q, e.canRead q 1 = true → RAMWindow q 1
  execRun : e.execRun = SailWalk e.canRead

def admitted (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Prop :=
  Match e ∧ Admissible (argsList a) 0 (readable m a) (writable m a) e m ∧
  RAMWindow (addr a.view) a.count ∧ RAMWindow (addr a.out) (2*a.count) ∧ RAMWindow (addr a.size) 8

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := Final
  admissible := admitted
  stack := stack
  exec := Exec
  returned e f := Returned e f ∧ SystemRegistersAgree e.sail f.sail
  samePublic := SamePublic

def stepBound (_ : Lantern.Reference.Memory) (a : Args) : Nat := 8+20*a.count

end Lantern.Proofs.RISCV64.lantern_e1_hex

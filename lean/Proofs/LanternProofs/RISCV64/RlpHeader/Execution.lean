import LanternProofs.RlpHeaderStores
import LanternModels.RISCV64.lantern_rlp_headImage
import LanternModels.RISCV64.lantern_rlp_prefixImage
import LanternProofs.RISCV64.lantern_node_pending.Decode
import LanternProofs.StoreSlotDivision

noncomputable section

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

namespace Lantern.Proofs.RISCV64.RlpHeader

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.RlpHeader Lantern.Models
open Lantern.Proofs.RlpHeader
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

def program (p : Bool) : Array (BitVec 32 × instruction) := #[
  (0x00053283,load 5 0),
  (0x00853303,load 6 8),
  (if p then 0x00100393 else 0x01700393,addi 7 0 (if p then 1 else 23)),
  (0x01758e13,addi 28 11 23),
  (0x03800e93,addi 29 0 56),
  (0x01d2f663,branch 5 29 12 .BGEU),
  (0x00530333,alu 6 6 5 .ADD),
  (0x02000063,branch 0 0 32 .BEQ),
  (0x03730313,addi 6 6 55),
  (0x005e0023,storeByte 5),
  (0xfffe0e13,addi 28 28 4095),
  (if p then 0x00138393 else 0xfff38393,addi 7 7 (if p then 1 else 4095)),
  (0x00130313,addi 6 6 1),
  (0x0082d293,shift 5 5 8 .SRLI),
  (0xfe0296e3,branch 5 0 8172 .BNE),
  (0x006e0023,storeByte 6),
  (0x0075b023,store 7 0),
  (0x00000513,addi 10 0 0),
  (0x00008067,returnInst)]

def linkedImage (p : Bool) : ByteArray :=
  ByteArray.mk (((program p).toList.flatMap fun row => (Encoding.base row.1).bytes).toArray)

def unrelocated (p : Bool) (i : Nat) : BitVec 32 :=
  match i with
  | 5 => 0x01d2f063
  | 7 => 0x00000063
  | _ => (program p)[i]!.1

theorem objectEncoding (p : Bool) :
    (if p then lantern_rlp_head.bytes0 else lantern_rlp_prefix.bytes0).data.toList =
    (List.range 19).flatMap (fun i => (Encoding.base (unrelocated p i)).bytes) := by cases p <;> decide
theorem branchRelocations (p : Bool) :
    (if p then lantern_rlp_head.relocations0 else lantern_rlp_prefix.relocations0) =
    [⟨20,".local+0x20","R_RISCV_BRANCH"⟩,⟨28,".local+0x3c","R_RISCV_BRANCH"⟩] := by cases p <;> decide
theorem imageSize (p : Bool) : (linkedImage p).size = 76 := by cases p <;> decide

def linkedByte (p : Bool) (i : Nat) : BitVec 8 := BitVec.ofNat 8 ((linkedImage p)[i]?.getD 0).toNat
abbrev half (p : Bool) (i : Nat) := halfAt (linkedByte p) i
abbrev word (p : Bool) (i : Nat) := Lantern.Proofs.RISCV64.Helpers.wordAt (linkedByte p) i
abbrev atIns (p : Bool) (i : Nat) := (program p)[i]!.2

set_option maxHeartbeats 5000000 in
theorem wordEncoding (p : Bool) (i : Fin 19) :
    word p (4 * (i.val : Nat)) = (program p)[i.val]!.1 := by cases p <;> decide +revert
set_option maxHeartbeats 5000000 in
theorem notCompressed (p : Bool) (i : Fin 19) :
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

structure Placed (p : Bool) (canRead : Addr → Nat → Bool) (base : Addr) (mem : Lantern.Reference.Memory) : Prop where
  window : RAMWindow base 76
  aligned : base.toNat % 2 = 0
  loaded : ∀ i < 76, mem (base + addr i) = linkedByte p i
  mapped : ∀ q, Within base.toNat 76 q → canRead q 1 = true

structure Match (e : Env) (p : Bool) : Prop where
  size : e.textBytes = 76
  entryOffset : e.entryOffset = 0
  view : e.view = StateAgrees e.canRead e.sail e.cpu
  board : e.board = ScalarBoard e.sail
  placed : e.placed = Placed p e.canRead e.base e.cpu.mem
  imageRead : e.imageRead = (∀ q, Within e.base.toNat 76 q → e.canRead q 1 = true)
  readableRAM : ∀ q, e.canRead q 1 = true → RAMWindow q 1
  execRun : e.execRun = SailWalk e.canRead

def admitted (forward : Bool) (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Prop :=
  Match e forward ∧ Admissible (argsList a) 0 (readable m a) (writable m a) e m ∧
  RAMWindow (addr a.view) 16 ∧ RAMWindow (addr a.out) 24

def machine (forward : Bool) : Lantern.Contract.Machine Args where
  Env := Env
  Final := Final
  admissible := admitted forward
  stack := stack
  exec := Exec
  returned e f := Returned e f ∧ SystemRegistersAgree e.sail f.sail
  samePublic := SamePublic

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 64

end Lantern.Proofs.RISCV64.RlpHeader

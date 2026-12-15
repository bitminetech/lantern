import LanternProofs.E1AbiCheckStores
import LanternModels.RISCV64.lantern_e1_abi_checkImage
import LanternProofs.RISCV64.lantern_node_pending.Decode
import LanternProofs.StoreSlotDivision

noncomputable section

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

namespace Lantern.Proofs.RISCV64.lantern_e1_abi_check

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.E1AbiCheck Lantern.Models
open Lantern.Proofs.E1AbiCheck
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

abbrev imm (rd rs : Reg) (v : BitVec 12) (op : iop) : instruction :=
  .Make_instruction_I (.ITYPE (v, .Regidx rs, .Regidx rd, op))

def program : Array (BitVec 32 × instruction) := #[
  (0x00000393,addi 7 0 0),
  (0x00053283,load 5 0),
  (0x0053e3b3,alu 7 7 5 .OR),
  (0x00853283,load 5 8),
  (0x0053e3b3,alu 7 7 5 .OR),
  (0x01053283,load 5 16),
  (0x0053e3b3,alu 7 7 5 .OR),
  (0x01853283,load 5 24),
  (0x0a000313,addi 6 0 160),
  (0x00831313,shift 6 6 8 .SLLI),
  (0x00030313,addi 6 6 0),
  (0x03031313,shift 6 6 48 .SLLI),
  (0x406282b3,alu 5 5 6 .SUB),
  (0x0053e3b3,alu 7 7 5 .OR),
  (0x02053283,load 5 32),
  (0x0053e3b3,alu 7 7 5 .OR),
  (0x02853283,load 5 40),
  (0x0053e3b3,alu 7 7 5 .OR),
  (0x03053283,load 5 48),
  (0x0053e3b3,alu 7 7 5 .OR),
  (0x03853283,load 5 56),
  (0x00000313,addi 6 0 0),
  (0x00831313,shift 6 6 8 .SLLI),
  (0x00130313,addi 6 6 1),
  (0x03031313,shift 6 6 48 .SLLI),
  (0x406282b3,alu 5 5 6 .SUB),
  (0x0053e3b3,alu 7 7 5 .OR),
  (0x04053283,load 5 64),
  (0x0053e3b3,alu 7 7 5 .OR),
  (0x04853283,load 5 72),
  (0x0053e3b3,alu 7 7 5 .OR),
  (0x05053283,load 5 80),
  (0x0053e3b3,alu 7 7 5 .OR),
  (0x05853283,load 5 88),
  (0x04000313,addi 6 0 64),
  (0x00831313,shift 6 6 8 .SLLI),
  (0x00130313,addi 6 6 1),
  (0x03031313,shift 6 6 48 .SLLI),
  (0x406282b3,alu 5 5 6 .SUB),
  (0x0053e3b3,alu 7 7 5 .OR),
  (0x06053283,load 5 96),
  (0x0053e3b3,alu 7 7 5 .OR),
  (0x06853283,load 5 104),
  (0x0053e3b3,alu 7 7 5 .OR),
  (0x07053283,load 5 112),
  (0x0053e3b3,alu 7 7 5 .OR),
  (0x07853283,load 5 120),
  (0x08000313,addi 6 0 128),
  (0x00831313,shift 6 6 8 .SLLI),
  (0x00130313,addi 6 6 1),
  (0x03031313,shift 6 6 48 .SLLI),
  (0x406282b3,alu 5 5 6 .SUB),
  (0x0053e3b3,alu 7 7 5 .OR),
  (0x08053283,load 5 128),
  (0x0053e3b3,alu 7 7 5 .OR),
  (0x08853283,load 5 136),
  (0x0053e3b3,alu 7 7 5 .OR),
  (0x09053283,load 5 144),
  (0x0053e3b3,alu 7 7 5 .OR),
  (0x09853283,load 5 152),
  (0x00000313,addi 6 0 0),
  (0x00831313,shift 6 6 8 .SLLI),
  (0x00230313,addi 6 6 2),
  (0x03031313,shift 6 6 48 .SLLI),
  (0x406282b3,alu 5 5 6 .SUB),
  (0x0053e3b3,alu 7 7 5 .OR),
  (0x0a053283,load 5 160),
  (0x0053e3b3,alu 7 7 5 .OR),
  (0x0a853283,load 5 168),
  (0x0053e3b3,alu 7 7 5 .OR),
  (0x0b053283,load 5 176),
  (0x0053e3b3,alu 7 7 5 .OR),
  (0x0b853283,load 5 184),
  (0x03000313,addi 6 0 48),
  (0x00831313,shift 6 6 8 .SLLI),
  (0x00030313,addi 6 6 0),
  (0x03031313,shift 6 6 48 .SLLI),
  (0x406282b3,alu 5 5 6 .SUB),
  (0x0053e3b3,alu 7 7 5 .OR),
  (0x0f053283,load 5 240),
  (0x0053e3b3,alu 7 7 5 .OR),
  (0x0f853283,load 5 248),
  (0x0053e3b3,alu 7 7 5 .OR),
  (0x10053283,load 5 256),
  (0x0053e3b3,alu 7 7 5 .OR),
  (0x10853283,load 5 264),
  (0x0053e3b3,alu 7 7 5 .OR),
  (0x11053283,load 5 272),
  (0x0053e3b3,alu 7 7 5 .OR),
  (0x11853283,load 5 280),
  (0x02000313,addi 6 0 32),
  (0x00831313,shift 6 6 8 .SLLI),
  (0x00030313,addi 6 6 0),
  (0x03031313,shift 6 6 48 .SLLI),
  (0x406282b3,alu 5 5 6 .SUB),
  (0x0053e3b3,alu 7 7 5 .OR),
  (0x14053283,load 5 320),
  (0x0053e3b3,alu 7 7 5 .OR),
  (0x14853283,load 5 328),
  (0x0053e3b3,alu 7 7 5 .OR),
  (0x15053283,load 5 336),
  (0x0053e3b3,alu 7 7 5 .OR),
  (0x15853283,load 5 344),
  (0x00800313,addi 6 0 8),
  (0x00831313,shift 6 6 8 .SLLI),
  (0x00030313,addi 6 6 0),
  (0x03031313,shift 6 6 48 .SLLI),
  (0x406282b3,alu 5 5 6 .SUB),
  (0x0053e3b3,alu 7 7 5 .OR),
  (0x16853283,load 5 360),
  (0x0053e3b3,alu 7 7 5 .OR),
  (0x17053283,load 5 368),
  (0x0053e3b3,alu 7 7 5 .OR),
  (0x17853283,load 5 376),
  (0x0053e3b3,alu 7 7 5 .OR),
  (0x18053283,load 5 384),
  (0x0053e3b3,alu 7 7 5 .OR),
  (0x18853283,load 5 392),
  (0x0053e3b3,alu 7 7 5 .OR),
  (0x19053283,load 5 400),
  (0x0053e3b3,alu 7 7 5 .OR),
  (0x19853283,load 5 408),
  (0x06000313,addi 6 0 96),
  (0x00831313,shift 6 6 8 .SLLI),
  (0x00030313,addi 6 6 0),
  (0x03031313,shift 6 6 48 .SLLI),
  (0x406282b3,alu 5 5 6 .SUB),
  (0x0053e3b3,alu 7 7 5 .OR),
  (0x20053283,load 5 512),
  (0x0053e3b3,alu 7 7 5 .OR),
  (0x20853283,load 5 520),
  (0x0053e3b3,alu 7 7 5 .OR),
  (0x21053283,load 5 528),
  (0x0053e3b3,alu 7 7 5 .OR),
  (0x21853283,load 5 536),
  (0x00800313,addi 6 0 8),
  (0x00831313,shift 6 6 8 .SLLI),
  (0x00030313,addi 6 6 0),
  (0x03031313,shift 6 6 48 .SLLI),
  (0x406282b3,alu 5 5 6 .SUB),
  (0x0053e3b3,alu 7 7 5 .OR),
  (0x22853283,load 5 552),
  (0x0053e3b3,alu 7 7 5 .OR),
  (0x23053283,load 5 560),
  (0x0053e3b3,alu 7 7 5 .OR),
  (0x23853283,load 5 568),
  (0x0053e3b3,alu 7 7 5 .OR),
  (0x00000313,addi 6 0 0),
  (0x00039463,branch 7 0 8 .BNE),
  (0x00100313,addi 6 0 1),
  (0x0065b023,store 6 0),
  (0x00000513,addi 10 0 0),
  (0x00008067,returnInst)]

def linkedImage : ByteArray :=
  ByteArray.mk (((program).toList.flatMap fun row => (Encoding.base row.1).bytes).toArray)

def unrelocated (i : Nat) : BitVec 32 :=
  match i with
  | 148 => 0x00039063
  | _ => (program)[i]!.1

theorem objectEncoding :
    lantern_e1_abi_check.bytes0.data.toList =
    (List.range 153).flatMap (fun i => (Encoding.base (unrelocated i)).bytes) := by decide
theorem branchRelocations :
    lantern_e1_abi_check.relocations0 =
    [⟨592,".local+0x258","R_RISCV_BRANCH"⟩] := by decide
theorem imageSize : (linkedImage).size = 612 := by decide

def linkedByte (i : Nat) : BitVec 8 := BitVec.ofNat 8 ((linkedImage)[i]?.getD 0).toNat
abbrev half (i : Nat) := halfAt (linkedByte) i
abbrev word (i : Nat) := Lantern.Proofs.RISCV64.Helpers.wordAt (linkedByte) i
abbrev atIns (i : Nat) := (program)[i]!.2

set_option maxHeartbeats 15000000 in
theorem wordEncoding (i : Fin 153) :
    word (4 * (i.val : Nat)) = (program)[i.val]!.1 := by decide +revert
set_option maxHeartbeats 15000000 in
theorem notCompressed (i : Fin 153) :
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
  window : RAMWindow base 612
  aligned : base.toNat % 2 = 0
  loaded : ∀ i < 612, mem (base + addr i) = linkedByte i
  mapped : ∀ q, Within base.toNat 612 q → canRead q 1 = true

structure Match (e : Env) : Prop where
  size : e.textBytes = 612
  entryOffset : e.entryOffset = 0
  view : e.view = StateAgrees e.canRead e.sail e.cpu
  board : e.board = ScalarBoard e.sail
  placed : e.placed = Placed e.canRead e.base e.cpu.mem
  imageRead : e.imageRead = (∀ q, Within e.base.toNat 612 q → e.canRead q 1 = true)
  readableRAM : ∀ q, e.canRead q 1 = true → RAMWindow q 1
  execRun : e.execRun = SailWalk e.canRead

def admitted (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Prop :=
  Match e ∧ Admissible (argsList a) 0 (readable m a) (writable m a) e m ∧
  RAMWindow (addr a.view) 576 ∧ RAMWindow (addr a.out) 8

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := Final
  admissible := admitted
  stack := stack
  exec := Exec
  returned e f := Returned e f ∧ SystemRegistersAgree e.sail f.sail
  samePublic := SamePublic

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 192

end Lantern.Proofs.RISCV64.lantern_e1_abi_check

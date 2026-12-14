import LanternModels.RISCV64.lantern_app_store_slotImage
import LanternProofs.RISCV64.lantern_node_pending.Decode
import LanternProofs.StoreSlotDivision

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_app_store_slot

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64 Lantern.Models.RISCV64.lantern_app_store_slot
open Lantern.Reference Lantern.Reference.AppStoreSlot
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Proofs.RISCV64.lantern_node_pending (Encoding addi)

abbrev load (dst : Reg) (imm : BitVec 12) : instruction :=
  .Make_instruction_L (.LOAD (imm, .Regidx 10, .Regidx dst, false, 8))
abbrev store : instruction := .Make_instruction_S (.STORE (0, .Regidx 30, .Regidx 11, 8))
abbrev alu (dst src rhs : Reg) (op : rop) : instruction :=
  .Make_instruction_R (.RTYPE (.Regidx rhs, .Regidx src, .Regidx dst, op))
abbrev shift (dst src : Reg) (imm : BitVec 6) (op : sop) : instruction :=
  .Make_instruction_S (.SHIFTIOP (imm, .Regidx src, .Regidx dst, op))
abbrev branch (x y : Reg) (imm : BitVec 13) (op : bop) : instruction :=
  .Make_instruction_B (.BTYPE (imm, .Regidx y, .Regidx x, op))
abbrev returnInst : instruction := .Make_instruction_J (.JALR (0, .Regidx 1, .Regidx 0))

def program : Array (BitVec 32 × instruction) := #[
  (0x00000f13, addi 30 0 0), (0x00053283, load 5 0), (0x00853303, load 6 8),
  (0x0462e063, branch 5 6 64 .BLTU), (0x406282b3, alu 5 5 6 .SUB),
  (0x19853303, load 6 408), (0x02030a63, branch 6 0 52 .BEQ),
  (0x00000393, addi 7 0 0), (0x04000e13, addi 28 0 64),
  (0x03f2de93, shift 29 5 63 .SRLI), (0x00129293, shift 5 5 1 .SLLI),
  (0x00139393, shift 7 7 1 .SLLI), (0x01d383b3, alu 7 7 29 .ADD),
  (0x001f1f13, shift 30 30 1 .SLLI), (0x0063e663, branch 7 6 12 .BLTU),
  (0x406383b3, alu 7 7 6 .SUB), (0x001f0f13, addi 30 30 1),
  (0xfffe0e13, addi 28 28 (-1)), (0xfc0e1ee3, branch 28 0 (-36) .BNE),
  (0x01e5b023, store), (0x00000513, addi 10 0 0), (0x00008067, returnInst)]

def linkedImage : ByteArray :=
  ByteArray.mk ((program.toList.flatMap fun row => (Encoding.base row.1).bytes).toArray)

def unrelocated (i : Nat) : BitVec 32 :=
  match i with
  | 3 => 0x0062e063
  | 6 => 0x00030063
  | 14 => 0x0063e063
  | 18 => 0x000e1063
  | _ => program[i]!.1

theorem objectEncoding : bytes0.data.toList =
    (List.range 22).flatMap (fun i => (Encoding.base (unrelocated i)).bytes) := by decide
theorem branchRelocations : relocations0 =
    [⟨12, ".local+0x4c", "R_RISCV_BRANCH"⟩, ⟨24, ".local+0x4c", "R_RISCV_BRANCH"⟩,
     ⟨56, ".local+0x44", "R_RISCV_BRANCH"⟩, ⟨72, ".local+0x24", "R_RISCV_BRANCH"⟩] := by decide
theorem imageSize : linkedImage.size = 88 := by decide

def linkedByte (i : Nat) : BitVec 8 := BitVec.ofNat 8 (linkedImage[i]?.getD 0).toNat
abbrev half (i : Nat) := halfAt linkedByte i
abbrev word (i : Nat) := Lantern.Proofs.RISCV64.Helpers.wordAt linkedByte i
abbrev atIns (i : Nat) := program[i]!.2

theorem wordEncoding (i : Fin 22) : word (4 * (i.val : Nat)) = program[i.val]!.1 := by decide +revert
theorem notCompressed (i : Fin 22) : isRVC (half (4 * (i.val : Nat))) = false := by decide +revert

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
  | .Make_instruction_J (.JALR (0, .Regidx 1, .Regidx 0)) => {s with pc := s.reg 1 &&& ~~~(1#64)}
  | _ => s

def accesses (s : CPU) : instruction → List DataAccess
  | .Make_instruction_L (.LOAD (off, .Regidx src, _, false, 8)) =>
      [⟨false, s.reg src + off.signExtend 64, 8⟩]
  | .Make_instruction_S (.STORE (off, _, .Regidx dst, 8)) =>
      [⟨true, s.reg dst + off.signExtend 64, 8⟩]
  | _ => []

abbrev SailWalk := GenericSailWalk isRetIns accesses cpuStep

structure Placed (canRead : Addr → Nat → Bool) (base : Addr) (mem : Lantern.Reference.Memory) : Prop where
  window : RAMWindow base 88
  aligned : base.toNat % 2 = 0
  loaded : ∀ i < 88, mem (base + addr i) = linkedByte i
  mapped : ∀ q, Within base.toNat 88 q → canRead q 1 = true

structure Match (e : Env) : Prop where
  size : e.textBytes = 88
  entryOffset : e.entryOffset = 0
  view : e.view = StateAgrees e.canRead e.sail e.cpu
  board : e.board = ScalarBoard e.sail
  placed : e.placed = Placed e.canRead e.base e.cpu.mem
  imageRead : e.imageRead = (∀ q, Within e.base.toNat 88 q → e.canRead q 1 = true)
  readableRAM : ∀ q, e.canRead q 1 = true → RAMWindow q 1
  execRun : e.execRun = SailWalk e.canRead

def admitted (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Prop :=
  Match e ∧ Admissible (argsList a) 0 (readable m a) (writable m a) e m ∧
  RAMWindow (addr a.timeView) viewBytes ∧ RAMWindow (addr a.out) 8

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := Final
  admissible := admitted
  stack := stack
  exec := Exec
  returned e f := Returned e f ∧ SystemRegistersAgree e.sail f.sail
  samePublic := SamePublic

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 780

end Lantern.Proofs.RISCV64.lantern_app_store_slot

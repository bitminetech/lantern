import LanternModels.RISCV64.lantern_seen_bits_roomImage
import LanternProofs.RISCV64.lantern_app_store_slot.Retire
import LanternReference.SeenBitsRoom

noncomputable section
namespace Lantern.Proofs.RISCV64.lantern_seen_bits_room

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64 Lantern.Models.RISCV64.lantern_seen_bits_room
open Lantern.Reference Lantern.Reference.SeenBitsRoom
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 3000000

abbrev ld (off : BitVec 5) (dst : BitVec 3) : instruction :=
  .Make_instruction_C (.C_LD (off, ⟨2⟩, ⟨dst⟩))
abbrev sub : instruction := .Make_instruction_C (.C_SUB (⟨5⟩, ⟨4⟩))
abbrev divisor : instruction := .Make_instruction_I (.ITYPE (320, .Regidx 0, .Regidx 12, .ADDI))
abbrev divInst : instruction := .Make_instruction_D (.DIV (.Regidx 12, .Regidx 13, .Regidx 13, true))
abbrev st : instruction := .Make_instruction_C (.C_SD (0, ⟨3⟩, ⟨5⟩))
abbrev zero : instruction := .Make_instruction_C (.C_LI (0, .Regidx 10))
abbrev retInst : instruction := .Make_instruction_C (.C_JR (.Regidx 1))

def instructions : Array instruction := #[ld 0 4, ld 2 5, sub, ld 1 4, sub, st, zero, retInst]
def halfwords : Array (BitVec 16) := #[0x6110, 0x6914, 0x8e91, 0x6510, 0x8e91, 0xe194, 0x4501, 0x8082]
abbrev atIns (i : Nat) : instruction := instructions[i]!
abbrev atHalf (i : Nat) : BitVec 16 := halfwords[i]!

def byte (i : Nat) : BitVec 8 := bytes0[i]!.toBitVec

theorem bodySize : bytes0.size = 24 := by decide
/-- Byte offsets of the eight compressed instructions around ADDI and DIVU. -/
def offset (i : Nat) := if i < 3 then 2 * i else 2 * i + 8
theorem objectEncoding (i : Fin 8) : halfAt byte (offset i.val) = atHalf i.val := by decide +revert
theorem compressed (i : Fin 8) : isRVC (atHalf i.val) = true := by decide +revert

/-- Only the final halfword can be fetched alongside bytes after the leaf.
The additional bytes must be mapped, with arbitrary values. -/
structure Placed (canRead : Addr → Nat → Bool) (base : Addr) (mem : Lantern.Reference.Memory) : Prop where
  window : RAMWindow base 26
  aligned : base.toNat % 2 = 0
  loaded : ∀ i < 24, mem (base + addr i) = byte i
  mapped : ∀ q, Within base.toNat 26 q → canRead q 1 = true

def expand (i : instruction) : instruction :=
  match i with
  | .Make_instruction_C (.C_LD (off, src, dst)) =>
      .Make_instruction_L (.LOAD ((off +++ 0#3).zeroExtend 12, creg2reg_idx src, creg2reg_idx dst, false, 8))
  | .Make_instruction_C (.C_SUB (rd, rs)) =>
      .Make_instruction_R (.RTYPE (creg2reg_idx rs, creg2reg_idx rd, creg2reg_idx rd, .SUB))
  | .Make_instruction_C (.C_SD (off, base, src)) =>
      .Make_instruction_S (.STORE ((off +++ 0#3).zeroExtend 12, creg2reg_idx src, creg2reg_idx base, 8))
  | .Make_instruction_C (.C_LI (v, dst)) =>
      .Make_instruction_I (.ITYPE (v.signExtend 12, .Regidx 0, dst, .ADDI))
  | .Make_instruction_C (.C_JR src) =>
      .Make_instruction_J (.JALR (0, src, .Regidx 0))
  | _ => i

abbrev setReg (s : CPU) (r : Reg) (v : Addr) : CPU := cpuPut (cpuAdvance s 2) r v

def cpuStep (s : CPU) (i : instruction) : CPU :=
  let isRVCInstruction := match i with | .Make_instruction_C _ => true | _ => false
  match expand i with
  | .Make_instruction_L (.LOAD (v, .Regidx r, .Regidx d, _, _)) =>
      setReg s d (read64Mem s.mem (s.reg r + v.signExtend 64))
  | .Make_instruction_R (.RTYPE (.Regidx r, .Regidx l, .Regidx d, .SUB)) =>
      setReg s d (s.reg l - s.reg r)
  | .Make_instruction_S (.STORE (v, .Regidx src, .Regidx base, _)) =>
      { cpuAdvance s 2 with mem := store64Mem s.mem (s.reg base + v.signExtend 64) (s.reg src) }
  | .Make_instruction_I (.ITYPE (imm, .Regidx r, .Regidx d, .ADDI)) =>
      cpuPut (cpuAdvance s (if isRVCInstruction then 2 else 4)) d (s.reg r + imm.signExtend 64)
  | .Make_instruction_D (.DIV (.Regidx y, .Regidx x, .Regidx d, true)) =>
      cpuPut (cpuAdvance s 4) d (s.reg x / s.reg y)
  | .Make_instruction_J (.JALR (_, .Regidx r, _)) => { s with pc := s.reg r }
  | _ => s

def accesses (s : CPU) (i : instruction) : List DataAccess :=
  match expand i with
  | .Make_instruction_L (.LOAD (v, .Regidx r, _, _, _)) => [⟨false, s.reg r + v.signExtend 64, 8⟩]
  | .Make_instruction_S (.STORE (v, _, .Regidx r, _)) => [⟨true, s.reg r + v.signExtend 64, 8⟩]
  | _ => []

abbrev SailWalk := GenericSailWalk isRetIns accesses cpuStep

structure Image (e : Env) : Prop where
  size : e.textBytes = 26
  entryOffset : e.entryOffset = 0
  view : e.view = StateAgrees e.canRead e.sail e.cpu
  board : e.board = ScalarBoard e.sail
  placed : e.placed = Placed e.canRead e.base e.cpu.mem
  imageRead : e.imageRead = (∀ q, Within e.base.toNat 26 q → e.canRead q 1 = true)
  readableRAM : ∀ q, e.canRead q 1 = true → RAMWindow q 1
  execRun : e.execRun = SailWalk e.canRead

def admitted (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Prop :=
  Image e ∧ Admissible (argsList a) 0 (spec.readable m a) (spec.writable m a) e m ∧
  RAMWindow (addr a.seen) a.extent ∧ RAMWindow (addr a.out) 8 ∧
  (∀ p, Within a.seen a.extent p → e.canRead p 1 = true)

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := Final
  admissible := admitted
  stack := stack
  exec := Exec
  returned e f := Returned e f ∧ SystemRegistersAgree e.sail f.sail
  samePublic := SamePublic

abbrev stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 10

end Lantern.Proofs.RISCV64.lantern_seen_bits_room

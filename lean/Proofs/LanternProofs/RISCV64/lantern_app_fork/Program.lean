import LanternReference.AppFork
import LanternModels.RISCV64.lantern_app_forkImage
import LanternProofs.RISCV64.lantern_app_store_slot.Retire

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_app_fork

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64 Lantern.Models.RISCV64.lantern_app_fork
open Lantern.Reference Lantern.Reference.AppFork
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Proofs.RISCV64.lantern_node_pending (Encoding addi)
open Lantern.Contract

set_option maxRecDepth 15000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

open lantern_app_store_slot (alu shift branch returnInst aluCpu branchCpu)

abbrev load (src dst : Reg) : instruction :=
  .Make_instruction_L (.LOAD (0, .Regidx src, .Regidx dst, false, 8))

abbrev store : instruction :=
  .Make_instruction_S (.STORE (0, .Regidx 6, .Regidx 12, 8))

abbrev jump : instruction := .Make_instruction_J (.JAL (-20, .Regidx 0))

def program (p : Preset) : Array (BitVec 32 × instruction) := #[
  (0x00053283, load 10 5),
  ((if p = .mainnet then 0x0052d293 else 0x0032d293), shift 5 5 (BitVec.ofNat 6 (epochShift p)) .SRLI),
  (0x07000313, addi 6 0 112), (0x00030c63, branch 6 0 24 .BEQ),
  (0x006583b3, alu 7 11 6 .ADD), (0x0003b383, load 7 7),
  (0x0072f663, branch 5 7 12 .BGEU), (0xff030313, addi 6 6 (-16)),
  (0xfedff06f, jump), (0x00435313, shift 6 6 4 .SRLI),
  (0x00663023, store), (0x00000513, addi 10 0 0), (0x00008067, returnInst)]

def presetBytes : Preset → ByteArray
  | .mainnet => bytes0
  | .minimal => bytes1

def presetRelocations : Preset → List Relocation
  | .mainnet => relocations0
  | .minimal => relocations1

def linkedImage (p : Preset) : ByteArray :=
  ByteArray.mk ((program p).toList.flatMap fun row => (Encoding.base row.1).bytes).toArray

def unrelocated (p : Preset) (i : Nat) : BitVec 32 :=
  match i with
  | 3 => 0x00030063
  | 6 => 0x0072f063
  | 8 => 0x0000006f
  | _ => (program p)[i]!.1

theorem objectEncoding (p : Preset) : (presetBytes p).data.toList =
    (List.range 13).flatMap (fun i => (Encoding.base (unrelocated p i)).bytes) := by cases p <;> decide

theorem branchRelocations (p : Preset) : presetRelocations p =
    [⟨12, ".local+0x24", "R_RISCV_BRANCH"⟩, ⟨24, ".local+0x24", "R_RISCV_BRANCH"⟩,
     ⟨32, ".local+0xc", "R_RISCV_JAL"⟩] := by cases p <;> decide

theorem imageSize (p : Preset) : (linkedImage p).size = 52 := by cases p <;> decide

def linkedByte (p : Preset) (i : Nat) : BitVec 8 := BitVec.ofNat 8 ((linkedImage p)[i]?.getD 0).toNat
abbrev half (p : Preset) (i : Nat) := halfAt (linkedByte p) i
abbrev word (p : Preset) (i : Nat) := Lantern.Proofs.RISCV64.Helpers.wordAt (linkedByte p) i
abbrev atIns (p : Preset) (i : Nat) := (program p)[i]!.2

theorem wordEncoding (p : Preset) (i : Fin 13) : word p (4 * (i.val : Nat)) = (program p)[i.val]!.1 := by cases p <;> decide +revert
theorem notCompressed (p : Preset) (i : Fin 13) : isRVC (half p (4 * (i.val : Nat))) = false := by cases p <;> decide +revert

def cpuStep (s : CPU) : instruction → CPU
  | .Make_instruction_B (.BTYPE (v, .Regidx rhs, .Regidx lhs, .BGEU)) =>
      branchCpu s (p := (s.reg rhs).toNat ≤ (s.reg lhs).toNat) v
  | .Make_instruction_J (.JAL (v, .Regidx 0)) => {s with pc := s.pc + v.signExtend 64}
  | i => lantern_app_store_slot.cpuStep s i

abbrev accesses := lantern_app_store_slot.accesses
abbrev SailWalk := GenericSailWalk isRetIns accesses cpuStep

structure Placed (preset : Preset) (canRead : Addr → Nat → Bool) (base : Addr)
    (mem : Lantern.Reference.Memory) : Prop where
  window : RAMWindow base 52
  aligned : base.toNat % 2 = 0
  loaded : ∀ i < 52, mem (base + addr i) = linkedByte preset i
  mapped : ∀ q, Within base.toNat 52 q → canRead q 1 = true

structure Match (e : Env) (preset : Preset) : Prop where
  size : e.textBytes = 52
  entryOffset : e.entryOffset = 0
  view : e.view = StateAgrees e.canRead e.sail e.cpu
  board : e.board = ScalarBoard e.sail
  placed : e.placed = Placed preset e.canRead e.base e.cpu.mem
  imageRead : e.imageRead = (∀ q, Within e.base.toNat 52 q → e.canRead q 1 = true)
  readableRAM : ∀ q, e.canRead q 1 = true → RAMWindow q 1
  execRun : e.execRun = SailWalk e.canRead

def admitted (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Prop :=
  Match e a.preset ∧ Admissible (argsList a) 0 (readable m a) (writable m a) e m ∧
  RAMWindow (addr a.slot) 8 ∧ RAMWindow (addr a.schedule) scheduleBytes ∧ RAMWindow (addr a.out) 8

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := Final
  admissible := admitted
  stack := stack
  exec := Exec
  returned e f := Returned e f ∧ SystemRegistersAgree e.sail f.sail
  samePublic := SamePublic

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 50

end Lantern.Proofs.RISCV64.lantern_app_fork

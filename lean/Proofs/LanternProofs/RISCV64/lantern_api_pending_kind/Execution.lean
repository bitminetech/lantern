import LanternReference.ApiPendingKind
import LanternModels.RISCV64.lantern_api_pending_kindImage
import LanternProofs.RISCV64.lantern_node_pending.Decode

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_api_pending_kind

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64 Lantern.Models.RISCV64.lantern_api_pending_kind
open Lantern.Reference Lantern.Reference.ApiPendingKind
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Proofs.RISCV64.lantern_node_pending (Encoding addi cli cret decode_8082 decodeEncoding)

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

abbrev loadOp : instruction := .Make_instruction_C (.C_LD (0, .Cregidx 2, .Cregidx 4))
abbrev store : instruction := .Make_instruction_C (.C_SD (0, .Cregidx 3, .Cregidx 2))
abbrev equalBranch : instruction := .Make_instruction_B (.BTYPE (20, .Regidx 5, .Regidx 12, .BEQ))
abbrev builderBranch : instruction := .Make_instruction_B (.BTYPE (8, .Regidx 5, .Regidx 12, .BGEU))

def program : List (Nat × Encoding × instruction) := [
  (0, .short 0x6110, loadOp),
  (2, .short 0x4509, cli 10 2),
  (4, .short 0x42b9, cli 5 14),
  (6, .base 0x00560a63, equalBranch),
  (10, .base 0xfb560513, addi 10 12 0xfb5),
  (14, .base 0x04e00293, addi 5 0 78),
  (18, .base 0x00567463, builderBranch),
  (22, .base 0xff160513, addi 10 12 0xff1),
  (26, .short 0xe188, store),
  (28, .short 0x4501, cli 10 0),
  (30, .short 0x8082, cret)
]

def linkedImage : ByteArray := ByteArray.mk (program.flatMap (fun i => i.2.1.bytes)).toArray

def unrelocated (row : Nat × Encoding × instruction) : Encoding :=
  match row.1 with
  | 6 => .base 0x00560063
  | 18 => .base 0x00567063
  | _ => row.2.1

theorem objectEncoding : bytes0.data.toList = program.flatMap (fun i => (unrelocated i).bytes) := by decide

theorem branchRelocations :
    relocations0 = [⟨6, ".local+0x1a", "R_RISCV_BRANCH"⟩, ⟨18, ".local+0x1a", "R_RISCV_BRANCH"⟩] := by
  decide

theorem imageSize : linkedImage.size = 32 := by decide

def linkedByte (i : Nat) : BitVec 8 := BitVec.ofNat 8 (linkedImage[i]?.getD 0).toNat
def lHalf (i : Nat) : BitVec 16 := (linkedByte (i + 1)).append (linkedByte i)
def lWord (i : Nat) : BitVec 32 :=
  (((linkedByte (i + 3)).append (linkedByte (i + 2))).append (linkedByte (i + 1))).append (linkedByte i)

def CodePlaced (base : Addr) (mem : Lantern.Reference.Memory) : Prop :=
  RAMWindow base 32 ∧ base.toNat % 4 = 0 ∧ ∀ i < 32, mem (base + addr i) = linkedByte i

def cpuStep (s : CPU) : instruction → CPU
  | .Make_instruction_C (.C_LD (0, .Cregidx 2, .Cregidx 4)) =>
      cpuPut (cpuAdvance s 2) 12 (read64Mem s.mem (s.reg 10))
  | .Make_instruction_C (.C_SD (0, .Cregidx 3, .Cregidx 2)) =>
      {cpuAdvance s 2 with mem := store64Mem s.mem (s.reg 11) (s.reg 10)}
  | .Make_instruction_C (.C_LI (v, .Regidx rd)) =>
      cpuPut (cpuAdvance s 2) rd (v.signExtend 64)
  | .Make_instruction_I (.ITYPE (v, .Regidx rs, .Regidx rd, .ADDI)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg rs + v.signExtend 64)
  | .Make_instruction_B (.BTYPE (v, .Regidx 5, .Regidx 12, .BEQ)) =>
      {s with pc := if s.reg 12 = s.reg 5 then s.pc + v.signExtend 64 else (cpuAdvance s 4).pc}
  | .Make_instruction_B (.BTYPE (v, .Regidx 5, .Regidx 12, .BGEU)) =>
      {s with pc := if (s.reg 5).toNat ≤ (s.reg 12).toNat then s.pc + v.signExtend 64 else (cpuAdvance s 4).pc}
  | .Make_instruction_C (.C_JR (.Regidx 1)) => {s with pc := s.reg 1 &&& ~~~(1#64)}
  | _ => s

def accesses (s : CPU) : instruction → List DataAccess
  | .Make_instruction_C (.C_LD (0, .Cregidx 2, .Cregidx 4)) => [⟨false, s.reg 10, 8⟩]
  | .Make_instruction_C (.C_SD (0, .Cregidx 3, .Cregidx 2)) => [⟨true, s.reg 11, 8⟩]
  | _ => []

abbrev SailWalk := GenericSailWalk isRetIns accesses cpuStep

structure Match (e : Env) (p : Preset) : Prop where
  variant : ∃ v ∈ variants, v.preset = p ∧ v.fork = none ∧ v.imageIdx = 0
  offset : e.entryOffset = 0
  size : e.textBytes = 32
  bound : e.bound = 0
  view : e.view = StateAgrees e.canRead e.sail e.cpu
  board : e.board = ScalarBoard e.sail
  placed : e.placed = CodePlaced e.base e.cpu.mem
  imageRead : e.imageRead = (∀ q, Within e.base.toNat 32 q → e.canRead q 1 = true)
  permittedRAM : ∀ q, e.canRead q 1 = true → RAMWindow q 1
  walk : e.execRun = SailWalk e.canRead

abbrev admitted (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  Match e a.preset ∧ Admissible (argsList a) 0 (readable m a) (writable m a) e m

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := Final
  admissible := admitted
  stack := stack
  exec := Exec
  returned e f := Returned e f ∧ SystemRegistersAgree e.sail f.sail
  samePublic := SamePublic

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 11

def offsets : Kind → List Nat
  | .consolidations => [0, 2, 4, 6, 26, 28, 30]
  | .builderPayments | .builderWithdrawals => [0, 2, 4, 6, 10, 14, 18, 26, 28, 30]
  | .deposits | .partialWithdrawals => [0, 2, 4, 6, 10, 14, 18, 22, 26, 28, 30]

def row (e : Env) (i : Nat) (data : List DataAccess) : Event :=
  ⟨e.base + addr i, e.cpu.reg 2, data, none⟩

def eventAt (e : Env) (a : Args) (i : Nat) : Event :=
  row e i (if i = 0 then [⟨false, addr a.op, 8⟩]
           else if i = 26 then [⟨true, addr a.out, 8⟩] else [])

def events (e : Env) (a : Args) (k : Kind) := (offsets k).map (eventAt e a)

end Lantern.Proofs.RISCV64.lantern_api_pending_kind

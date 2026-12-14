import LanternReference.NodePending
import LanternModels.RISCV64.lantern_node_pendingImage
import LanternProofs.RISCV64.SailDataHelpers

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_node_pending

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64 Lantern.Models.RISCV64.lantern_node_pending
open Lantern.Reference Lantern.Reference.NodePending
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def active (f : Fork) : Bool := available f .deposits

def imageIndex (p : Preset) (f : Fork) : Nat :=
  if active f then if p == .mainnet then (if f == .gloas then 2 else 1)
    else (if f == .gloas then 4 else 3) else 0

def objectImage (p : Preset) (f : Fork) : ByteArray :=
  if active f then if p == .mainnet then (if f == .gloas then bytes2 else bytes1)
    else (if f == .gloas then bytes4 else bytes3) else bytes0

theorem selectedVariant (p : Preset) (f : Fork) :
    (⟨none, p, some f, imageIndex p f⟩ : Variant) ∈ variants := by
  cases p <;> cases f <;> decide

abbrev addi (d s : Reg) (imm : BitVec 12) : instruction :=
  .Make_instruction_I (.ITYPE (imm, .Regidx s, .Regidx d, .ADDI))

abbrev ldu (d : Reg) (imm : BitVec 12) : instruction :=
  .Make_instruction_L (.LOAD (imm, .Regidx 17, .Regidx d, false, 8))

abbrev st (s : Reg) (imm : BitVec 12) : instruction :=
  .Make_instruction_S (.STORE (imm, .Regidx s, .Regidx 12, 8))

abbrev lui (imm : BitVec 20) : instruction := .Make_instruction_U (.UTYPE (imm, .Regidx 6, .LUI))
abbrev clui (imm : BitVec 6) : instruction := .Make_instruction_C (.C_LUI (imm, .Regidx 6))
abbrev cli (d : Reg) (imm : BitVec 6) : instruction := .Make_instruction_C (.C_LI (imm, .Regidx d))
abbrev cret : instruction := .Make_instruction_C (.C_JR (.Regidx 1))
abbrev kindLoad : instruction := .Make_instruction_C (.C_LD (0, .Cregidx 3, .Cregidx 3))
abbrev zeroBranch (d : BitVec 8) : instruction := .Make_instruction_C (.C_BEQZ (d, .Cregidx 3))
abbrev equalBranch (d : BitVec 13) : instruction :=
  .Make_instruction_B (.BTYPE (d, .Regidx 5, .Regidx 11, .BEQ))
abbrev jump (d : BitVec 11) : instruction := .Make_instruction_C (.C_J d)
abbrev descriptor : instruction := .Make_instruction_R (.RTYPE (.Regidx 6, .Regidx 10, .Regidx 17, .ADD))

inductive Encoding where
  | base (word : BitVec 32)
  | short (half : BitVec 16)

def Encoding.bytes : Encoding → List UInt8
  | .base w => (List.range 4).map fun i => UInt8.ofNat (w.toNat / 256 ^ i)
  | .short w => (List.range 2).map fun i => UInt8.ofNat (w.toNat / 256 ^ i)

def program0 : List (Nat × Encoding × instruction) := [
  (0, .base 0x04200513, addi 10 0 0x42),
  (4, .short 0x8082, cret)
]

def program1 : List (Nat × Encoding × instruction) := [
  (0, .short 0x618c, kindLoad),
  (2, .short 0xc991, zeroBranch 10),
  (4, .short 0x4285, cli 5 1),
  (6, .base 0x00558f63, equalBranch 30),
  (10, .short 0x4289, cli 5 2),
  (12, .base 0x02558263, equalBranch 36),
  (16, .base 0x04200513, addi 10 0 0x42),
  (20, .short 0x8082, cret),
  (22, .base 0x0029c337, lui 0x29c),
  (26, .base 0x2b830313, addi 6 6 0x2b8),
  (30, .base 0x0c000e13, addi 28 0 0xc0),
  (34, .short 0xa821, jump 12),
  (36, .base 0x0029c337, lui 0x29c),
  (40, .base 0x2c830313, addi 6 6 0x2c8),
  (44, .short 0x4e61, cli 28 24),
  (46, .short 0xa031, jump 6),
  (48, .base 0x0029c337, lui 0x29c),
  (52, .base 0x2d830313, addi 6 6 0x2d8),
  (56, .short 0x4e41, cli 28 16),
  (58, .base 0x006508b3, descriptor),
  (62, .base 0x0008b303, ldu 6 0),
  (66, .base 0x0088b383, ldu 7 8),
  (70, .base 0x00663023, st 6 0),
  (74, .base 0x00763423, st 7 8),
  (78, .base 0x01c63823, st 28 16),
  (82, .short 0x4501, cli 10 0),
  (84, .short 0x8082, cret)
]

def program2 : List (Nat × Encoding × instruction) := [
  (0, .short 0x618c, kindLoad),
  (2, .short 0xc185, zeroBranch 16),
  (4, .short 0x4285, cli 5 1),
  (6, .base 0x02558563, equalBranch 42),
  (10, .short 0x4289, cli 5 2),
  (12, .base 0x02558863, equalBranch 48),
  (16, .short 0x428d, cli 5 3),
  (18, .base 0x02558b63, equalBranch 54),
  (22, .short 0x4291, cli 5 4),
  (24, .base 0x04558163, equalBranch 66),
  (28, .base 0x04200513, addi 10 0 0x42),
  (32, .short 0x8082, cret),
  (34, .base 0x0029c337, lui 0x29c),
  (38, .base 0x2c830313, addi 6 6 0x2c8),
  (42, .base 0x0c000e13, addi 28 0 0xc0),
  (46, .short 0xa825, jump 28),
  (48, .base 0x0029c337, lui 0x29c),
  (52, .base 0x2d830313, addi 6 6 0x2d8),
  (56, .short 0x4e61, cli 28 24),
  (58, .short 0xa035, jump 22),
  (60, .base 0x0029c337, lui 0x29c),
  (64, .base 0x2e830313, addi 6 6 0x2e8),
  (68, .short 0x4e41, cli 28 16),
  (70, .short 0xa005, jump 16),
  (72, .base 0x0029d337, lui 0x29d),
  (76, .base 0x91030313, addi 6 6 0x910),
  (80, .base 0x04000393, addi 7 0 0x40),
  (84, .base 0x03800e13, addi 28 0 0x38),
  (88, .short 0xa829, jump 13),
  (90, .base 0x0029d337, lui 0x29d),
  (94, .base 0x71030313, addi 6 6 0x710),
  (98, .base 0x02800e13, addi 28 0 0x28),
  (102, .base 0x006508b3, descriptor),
  (106, .base 0x0008b303, ldu 6 0),
  (110, .base 0x0088b383, ldu 7 8),
  (114, .base 0x00663023, st 6 0),
  (118, .base 0x00763423, st 7 8),
  (122, .base 0x01c63823, st 28 16),
  (126, .short 0x4501, cli 10 0),
  (128, .short 0x8082, cret)
]

def program3 : List (Nat × Encoding × instruction) := [
  (0, .short 0x618c, kindLoad),
  (2, .short 0xc991, zeroBranch 10),
  (4, .short 0x4285, cli 5 1),
  (6, .base 0x00558e63, equalBranch 28),
  (10, .short 0x4289, cli 5 2),
  (12, .base 0x02558063, equalBranch 32),
  (16, .base 0x04200513, addi 10 0 0x42),
  (20, .short 0x8082, cret),
  (22, .short 0x630d, clui 3),
  (24, .base 0x8b830313, addi 6 6 0x8b8),
  (28, .base 0x0c000e13, addi 28 0 0xc0),
  (32, .short 0xa811, jump 10),
  (34, .short 0x630d, clui 3),
  (36, .base 0x8c830313, addi 6 6 0x8c8),
  (40, .short 0x4e61, cli 28 24),
  (42, .short 0xa029, jump 5),
  (44, .short 0x630d, clui 3),
  (46, .base 0x8d830313, addi 6 6 0x8d8),
  (50, .short 0x4e41, cli 28 16),
  (52, .base 0x006508b3, descriptor),
  (56, .base 0x0008b303, ldu 6 0),
  (60, .base 0x0088b383, ldu 7 8),
  (64, .base 0x00663023, st 6 0),
  (68, .base 0x00763423, st 7 8),
  (72, .base 0x01c63823, st 28 16),
  (76, .short 0x4501, cli 10 0),
  (78, .short 0x8082, cret)
]

def program4 : List (Nat × Encoding × instruction) := [
  (0, .short 0x618c, kindLoad),
  (2, .short 0xc185, zeroBranch 16),
  (4, .short 0x4285, cli 5 1),
  (6, .base 0x02558463, equalBranch 40),
  (10, .short 0x4289, cli 5 2),
  (12, .base 0x02558663, equalBranch 44),
  (16, .short 0x428d, cli 5 3),
  (18, .base 0x02558863, equalBranch 48),
  (22, .short 0x4291, cli 5 4),
  (24, .base 0x02558c63, equalBranch 56),
  (28, .base 0x04200513, addi 10 0 0x42),
  (32, .short 0x8082, cret),
  (34, .short 0x630d, clui 3),
  (36, .base 0x8c830313, addi 6 6 0x8c8),
  (40, .base 0x0c000e13, addi 28 0 0xc0),
  (44, .short 0xa03d, jump 23),
  (46, .short 0x630d, clui 3),
  (48, .base 0x8d830313, addi 6 6 0x8d8),
  (52, .short 0x4e61, cli 28 24),
  (54, .short 0xa015, jump 18),
  (56, .short 0x630d, clui 3),
  (58, .base 0x8e830313, addi 6 6 0x8e8),
  (62, .short 0x4e41, cli 28 16),
  (64, .short 0xa829, jump 13),
  (66, .short 0x630d, clui 3),
  (68, .base 0x99830313, addi 6 6 0x998),
  (72, .short 0x43c1, cli 7 16),
  (74, .base 0x03800e13, addi 28 0 0x38),
  (78, .short 0xa821, jump 12),
  (80, .short 0x630d, clui 3),
  (82, .base 0xd1830313, addi 6 6 0xd18),
  (86, .base 0x02800e13, addi 28 0 0x28),
  (90, .base 0x006508b3, descriptor),
  (94, .base 0x0008b303, ldu 6 0),
  (98, .base 0x0088b383, ldu 7 8),
  (102, .base 0x00663023, st 6 0),
  (106, .base 0x00763423, st 7 8),
  (110, .base 0x01c63823, st 28 16),
  (114, .short 0x4501, cli 10 0),
  (116, .short 0x8082, cret)
]

def program (p : Preset) (f : Fork) : List (Nat × Encoding × instruction) :=
  if active f then if p == .mainnet then (if f == .gloas then program2 else program1)
    else (if f == .gloas then program4 else program3) else program0

def instructions (p : Preset) (f : Fork) : List (Encoding × instruction) :=
  (program p f).map Prod.snd

def linkedImage (p : Preset) (f : Fork) : ByteArray :=
  ByteArray.mk ((instructions p f).flatMap (fun i => i.1.bytes)).toArray

def fetchBytes (p : Preset) (f : Fork) : Nat :=
  (linkedImage p f).size + 2

theorem unchangedSize (p : Preset) (f : Fork) :
    (objectImage p f).size = (linkedImage p f).size := by
  cases p <;> cases f <;> decide

def decodeEncoding (e : Encoding) : SailM instruction :=
  match e with
  | .base w => ext_decode w
  | .short w => ext_decode_compressed w

def cpuStep (s : CPU) : instruction → CPU
  | .Make_instruction_U (.UTYPE (imm, .Regidx rd, .LUI)) =>
      cpuPut (cpuAdvance s 4) rd ((imm +++ 0#12).signExtend 64)
  | .Make_instruction_C (.C_LUI (imm, .Regidx rd)) =>
      cpuPut (cpuAdvance s 2) rd ((imm.signExtend 20 +++ 0#12).signExtend 64)
  | .Make_instruction_I (.ITYPE (imm, .Regidx rs, .Regidx rd, .ADDI)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg rs + imm.signExtend 64)
  | .Make_instruction_C (.C_LD (0, .Cregidx 3, .Cregidx 3)) =>
      cpuPut (cpuAdvance s 2) 11 (read64Mem s.mem (s.reg 11))
  | .Make_instruction_C (.C_BEQZ (imm, .Cregidx 3)) =>
      {s with pc := if s.reg 11 = 0 then s.pc + (imm +++ 0#1).signExtend 64
                   else (cpuAdvance s 2).pc}
  | .Make_instruction_B (.BTYPE (imm, .Regidx 5, .Regidx 11, .BEQ)) =>
      {s with pc := if s.reg 11 = s.reg 5 then s.pc + imm.signExtend 64 else (cpuAdvance s 4).pc}
  | .Make_instruction_C (.C_J imm) =>
      {s with pc := s.pc + (imm +++ 0#1).signExtend 64}
  | .Make_instruction_R (.RTYPE (.Regidx rs2, .Regidx rs1, .Regidx rd, .ADD)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg rs1 + s.reg rs2)
  | .Make_instruction_L (.LOAD (imm, .Regidx rs, .Regidx rd, false, 8)) =>
      cpuPut (cpuAdvance s 4) rd (read64Mem s.mem (s.reg rs + imm.signExtend 64))
  | .Make_instruction_S (.STORE (imm, .Regidx rs, .Regidx base, 8)) =>
      { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg base + imm.signExtend 64) (s.reg rs) }
  | .Make_instruction_C (.C_LI (imm, .Regidx rd)) =>
      cpuPut (cpuAdvance s 2) rd (imm.signExtend 64)
  | .Make_instruction_C (.C_JR (.Regidx rs)) =>
      { s with pc := s.reg rs &&& ~~~(1#64) }
  | _ => s

def accesses (s : CPU) : instruction → List DataAccess
  | .Make_instruction_C (.C_LD (0, .Cregidx 3, .Cregidx 3)) => [⟨false, s.reg 11, 8⟩]
  | .Make_instruction_L (.LOAD (imm, .Regidx rs, _, false, 8)) =>
      [⟨false, s.reg rs + imm.signExtend 64, 8⟩]
  | .Make_instruction_S (.STORE (imm, .Regidx _, .Regidx base, 8)) =>
      [⟨true, s.reg base + imm.signExtend 64, 8⟩]
  | _ => []

abbrev SailWalk := GenericSailWalk isRetIns accesses cpuStep

def stepBound (_ : Lantern.Reference.Memory) (a : Args) : Nat := (instructions a.preset a.fork).length

end Lantern.Proofs.RISCV64.lantern_node_pending

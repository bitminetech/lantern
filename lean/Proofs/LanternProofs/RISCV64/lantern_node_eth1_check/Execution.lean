import LanternReference.NodeEth1Check
import LanternModels.RISCV64.lantern_node_eth1_checkImage
import LanternProofs.RISCV64.SailDataHelpers

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_node_eth1_check

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64 Lantern.Models.RISCV64.lantern_node_eth1_check
open Lantern.Reference Lantern.Reference.NodeEth1Check
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem


def image (p : Preset) (f : Fork) : ByteArray :=
  if p == .mainnet then
    if compares f then bytes1 else if deprecated f then bytes2 else bytes0
  else
    if compares f then bytes4 else if deprecated f then bytes5 else bytes3

def imageIndex (p : Preset) (f : Fork) : Nat :=
  (if p == .mainnet then 0 else 3) + (if compares f then 1 else if deprecated f then 2 else 0)
theorem selectedVariant (p : Preset) (f : Fork) :
    (⟨none, p, some f, imageIndex p f⟩ : Variant) ∈ variants := by
  cases p <;> cases f <;> decide

def fetchBytes (p : Preset) (f : Fork) : Nat :=
  (image p f).size + 2

abbrev addi (d s : Reg) (imm : BitVec 12) : instruction :=
  .Make_instruction_I (.ITYPE (imm, .Regidx s, .Regidx d, .ADDI))

abbrev ldu (d : Reg) (imm : BitVec 12) : instruction :=
  .Make_instruction_L (.LOAD (imm, .Regidx 17, .Regidx d, false, 8))

abbrev st (s : Reg) (imm : BitVec 12) : instruction :=
  .Make_instruction_S (.STORE (imm, .Regidx s, .Regidx 11, 8))


abbrev lui (v : BitVec 20) : instruction := .Make_instruction_U (.UTYPE (v, .Regidx 17, .LUI))
abbrev clui (v : BitVec 6) : instruction := .Make_instruction_C (.C_LUI (v, .Regidx 17))
abbrev cadd : instruction := .Make_instruction_C (.C_ADD (.Regidx 17, .Regidx 10))
abbrev cli (r : Reg) (v : BitVec 6) : instruction := .Make_instruction_C (.C_LI (v, .Regidx r))
abbrev cret : instruction := .Make_instruction_C (.C_JR (.Regidx 1))
abbrev alloc : instruction := .Make_instruction_C (.C_ADDI16SP 58)
abbrev release : instruction := .Make_instruction_C (.C_ADDI16SP 6)
abbrev spStore (n : BitVec 6) (r : Reg) : instruction := .Make_instruction_C (.C_SDSP (n, .Regidx r))
abbrev spLoad (n : BitVec 6) (r : Reg) : instruction := .Make_instruction_C (.C_LDSP (n, .Regidx r))
abbrev compare : instruction := .Make_instruction_R (.RTYPE (.Regidx 7, .Regidx 5, .Regidx 6, .SUB))
abbrev choose : instruction := .Make_instruction_R (.RTYPE (.Regidx 6, .Regidx 0, .Regidx 6, .SLTU))
inductive Encoding where
  | base (word : BitVec 32)
  | short (half : BitVec 16)

def Encoding.bytes : Encoding → List UInt8
  | .base w => (List.range 4).map fun i => UInt8.ofNat (w.toNat / 256 ^ i)
  | .short w => (List.range 2).map fun i => UInt8.ofNat (w.toNat / 256 ^ i)


def saves : List (Encoding × instruction) := [(.short 0x711d, alloc),
  (.short 0xe006, spStore 0 1),
  (.short 0xe426, spStore 1 9),
  (.short 0xe84a, spStore 2 18),
  (.short 0xec4e, spStore 3 19),
  (.short 0xf052, spStore 4 20),
  (.short 0xf456, spStore 5 21),
  (.short 0xf85a, spStore 6 22),
  (.short 0xfc5e, spStore 7 23),
  (.short 0xe0e2, spStore 8 24),
  (.short 0xe4e6, spStore 9 25),
  (.short 0xe8ea, spStore 10 26)]

def restores : List (Encoding × instruction) := [(.short 0x6082, spLoad 0 1),
  (.short 0x64a2, spLoad 1 9),
  (.short 0x6942, spLoad 2 18),
  (.short 0x69e2, spLoad 3 19),
  (.short 0x7a02, spLoad 4 20),
  (.short 0x7aa2, spLoad 5 21),
  (.short 0x7b42, spLoad 6 22),
  (.short 0x7be2, spLoad 7 23),
  (.short 0x6c06, spLoad 8 24),
  (.short 0x6ca6, spLoad 9 25),
  (.short 0x6d46, spLoad 10 26),
  (.short 0x6125, release),
  (.short 0x8082, cret)]

def publish : List (Encoding × instruction) := [(.base 0x0065b023, st 6 0),
  (.base 0x0055b423, st 5 8),
  (.short 0x4501, cli 10 0)]

def indexInstructions (p : Preset) : List (Encoding × instruction) :=
  (if p == .mainnet then [(.base 0x000808b7, lui 0x80)] else [(.short 0x6885, clui 1)]) ++
  [(.base 0x12088893, addi 17 17 0x120),
  (.short 0x98aa, cadd),
  (.base 0x0008b283, ldu 5 0),
  (.short 0x4305, cli 6 1)]

def flagInstructions (p : Preset) (f : Fork) : List (Encoding × instruction) :=
  if compares f then
    (if p == .mainnet then [(.base 0x0029c8b7, lui 0x29c),
  (.base 0x28888893, addi 17 17 0x288)] else [(.short 0x688d, clui 3),
  (.base 0x88888893, addi 17 17 0x888)]) ++
    [(.short 0x98aa, cadd),
  (.base 0x0008b383, ldu 7 0),
  (.base 0x40728333, compare),
  (.base 0x00603333, choose)]
  else if deprecated f then [(.short 0x4301, cli 6 0)] else []

def instructions (p : Preset) (f : Fork) : List (Encoding × instruction) :=
  saves ++ indexInstructions p ++ flagInstructions p f ++ publish ++ restores

theorem offsetsMatch (p : Preset) :
    (if p == .mainnet then (0x80000#64 + (0x120#12).signExtend 64,
      0x29c000#64 + (0x288#12).signExtend 64)
    else (0x1000#64 + (0x120#12).signExtend 64, 0x3000#64 + (0x888#12).signExtend 64)) =
      (addr (indexOffset p), addr (requestsOffset p)) := by cases p <;> decide
theorem encodingMatches (p : Preset) (f : Fork) :
    ((instructions p f).flatMap (fun pair => pair.1.bytes)) = (image p f).data.toList := by
  cases p <;> cases f <;> decide

def decodeEncoding (e : Encoding) : SailM instruction :=
  match e with
  | .base w => ext_decode w
  | .short w => ext_decode_compressed w

def cpuStep (s : CPU) : instruction → CPU
  | .Make_instruction_C (.C_ADDI16SP 58#6) => cpuPut (cpuAdvance s 2) 2 (s.reg 2 - 96)
  | .Make_instruction_C (.C_ADDI16SP 6#6) => cpuPut (cpuAdvance s 2) 2 (s.reg 2 + 96)
  | .Make_instruction_C (.C_SDSP (n, .Regidx r)) =>
      { cpuAdvance s 2 with mem := store64Mem s.mem (s.reg 2 + (n.zeroExtend 64 <<< 3)) (s.reg r) }
  | .Make_instruction_C (.C_LDSP (n, .Regidx r)) =>
      cpuPut (cpuAdvance s 2) r (read64Mem s.mem (s.reg 2 + (n.zeroExtend 64 <<< 3)))
  | .Make_instruction_R (.RTYPE (.Regidx y, .Regidx x, .Regidx d, .SUB)) =>
      cpuPut (cpuAdvance s 4) d (s.reg x - s.reg y)
  | .Make_instruction_R (.RTYPE (.Regidx y, .Regidx x, .Regidx d, .SLTU)) =>
      cpuPut (cpuAdvance s 4) d (if (s.reg x).toNat < (s.reg y).toNat then 1 else 0)
  | .Make_instruction_U (.UTYPE (imm, .Regidx rd, .LUI)) =>
      cpuPut (cpuAdvance s 4) rd ((imm +++ 0#12).signExtend 64)
  | .Make_instruction_C (.C_LUI (imm, .Regidx rd)) =>
      cpuPut (cpuAdvance s 2) rd ((imm.signExtend 20 +++ 0#12).signExtend 64)
  | .Make_instruction_I (.ITYPE (imm, .Regidx rs, .Regidx rd, .ADDI)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg rs + imm.signExtend 64)
  | .Make_instruction_C (.C_ADD (.Regidx d, .Regidx r)) =>
      cpuPut (cpuAdvance s 2) d (s.reg d + s.reg r)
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
  | .Make_instruction_C (.C_SDSP (n, _)) => [⟨true, s.reg 2 + (n.zeroExtend 64 <<< 3), 8⟩]
  | .Make_instruction_C (.C_LDSP (n, _)) => [⟨false, s.reg 2 + (n.zeroExtend 64 <<< 3), 8⟩]
  | .Make_instruction_L (.LOAD (imm, .Regidx rs, _, false, 8)) =>
      [⟨false, s.reg rs + imm.signExtend 64, 8⟩]
  | .Make_instruction_S (.STORE (imm, .Regidx _, .Regidx base, 8)) =>
      [⟨true, s.reg base + imm.signExtend 64, 8⟩]
  | _ => []

abbrev SailWalk := GenericSailWalk isRetIns accesses cpuStep

def stepBound (_ : Lantern.Reference.Memory) (a : Args) : Nat := (instructions a.preset a.fork).length

end Lantern.Proofs.RISCV64.lantern_node_eth1_check

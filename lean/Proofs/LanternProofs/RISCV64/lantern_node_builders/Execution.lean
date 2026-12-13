import LanternReference.NodeBuilders
import LanternModels.RISCV64.lantern_node_buildersImage
import LanternProofs.RISCV64.SailDataHelpers

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_node_builders

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64 Lantern.Models.RISCV64.lantern_node_builders
open Lantern.Reference Lantern.Reference.NodeBuilders
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

def image (p : Preset) (f : Fork) : ByteArray :=
  if hasBuilders f then if p == .mainnet then bytes1 else bytes2 else bytes0

def imageIndex (p : Preset) (f : Fork) : Nat :=
  if f == .gloas then if p == .mainnet then 1 else 2 else 0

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

abbrev lui : instruction := .Make_instruction_U (.UTYPE (0x29c, .Regidx 17, .LUI))
abbrev clui : instruction := .Make_instruction_C (.C_LUI (3, .Regidx 17))
abbrev cadd : instruction := .Make_instruction_C (.C_ADD (.Regidx 17, .Regidx 10))
abbrev cli : instruction := .Make_instruction_C (.C_LI (0, .Regidx 10))
abbrev cret : instruction := .Make_instruction_C (.C_JR (.Regidx 1))

inductive Encoding where
  | base (word : BitVec 32)
  | short (half : BitVec 16)

def Encoding.bytes : Encoding → List UInt8
  | .base w => (List.range 4).map fun i => UInt8.ofNat (w.toNat / 256 ^ i)
  | .short w => (List.range 2).map fun i => UInt8.ofNat (w.toNat / 256 ^ i)

def offsetPrefix (p : Preset) : List (Encoding × instruction) :=
  if p == .mainnet then [(.base 0x0029c8b7, lui), (.base 0x4f888893, addi 17 17 0x4f8)]
  else [(.short 0x688d, clui), (.base 0x97888893, addi 17 17 0x978)]

def body : List (Encoding × instruction) :=
  [(.short 0x98aa, cadd), (.base 0x0008b283, ldu 5 0), (.base 0x0088b303, ldu 6 8),
   (.base 0x0055b023, st 5 0), (.base 0x0065b423, st 6 8), (.base 0x06000293, addi 5 0 96),
   (.base 0x0055b823, st 5 16), (.short 0x4501, cli), (.short 0x8082, cret)]

def instructions (p : Preset) (f : Fork) : List (Encoding × instruction) :=
  if hasBuilders f then offsetPrefix p ++ body else [(.base 0x04200513, addi 10 0 66), (.short 0x8082, cret)]

theorem encodingMatches (p : Preset) (f : Fork) :
    ((instructions p f).flatMap (fun pair => pair.1.bytes)) = (image p f).data.toList := by
  cases p <;> cases f <;> decide

theorem offsetSequence (p : Preset) :
    (if p == .mainnet then (0x29c000#64 + (0x4f8#12).signExtend 64)
      else (0x3000#64 + (0x978#12).signExtend 64)) = addr (buildersRef p) := by
  cases p <;> decide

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
  | .Make_instruction_L (.LOAD (imm, .Regidx rs, _, false, 8)) =>
      [⟨false, s.reg rs + imm.signExtend 64, 8⟩]
  | .Make_instruction_S (.STORE (imm, .Regidx _, .Regidx base, 8)) =>
      [⟨true, s.reg base + imm.signExtend 64, 8⟩]
  | _ => []

abbrev SailWalk := GenericSailWalk isRetIns accesses cpuStep

def stepBound (_ : Lantern.Reference.Memory) (a : Args) : Nat := (instructions a.preset a.fork).length

end Lantern.Proofs.RISCV64.lantern_node_builders

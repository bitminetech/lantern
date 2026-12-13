import LanternModels.RISCV64.lantern_can_builder_cover_bidImage
import LanternProofs.RISCV64.lantern_can_builder_cover_bid.CalleeTrace

/-! Executable placement for the direct call from the Gloas cover-bid kernel to
its pending-balance leaf. The signed call immediates are checked after linking. -/

namespace Lantern.Proofs.RISCV64.lantern_can_builder_cover_bid

open Lantern.Models Lantern.Models.RISCV64
open Lantern.Models.RISCV64.lantern_can_builder_cover_bid
open Lantern.Proofs.RISCV64.SailData
open Lantern.Reference (Memory Within)

abbrev objectBytes : Preset → ByteArray
  | .mainnet => bytes0
  | .minimal => bytes1

def callOffset : Preset → Nat
  | .mainnet => 0x5c
  | .minimal => 0x58

/-- Validated relocations for signed local branches, in canonical ELF spelling. -/
def localRelocations : Preset → List (Nat × Nat × Bool)
  | .mainnet => [(0x48, 0xfc, false), (0x64, 0xc6, true), (0x8a, 0xfc, false),
                 (0xa8, 0xe0, false), (0xac, 0xc4, false)]
  | .minimal => [(0x44, 0xf4, false), (0x60, 0xbe, true), (0x82, 0xf4, false),
                 (0xa0, 0xd8, false), (0xa4, 0xbc, false)]

def rawWord (b : ByteArray) (off width : Nat) : Nat :=
  ((List.range width).map fun i => (b[off + i]?.getD 0).toNat <<< (i * 8)).foldl (· ||| ·) 0

/-- B-type immediate bits, without touching the funct3, operand or opcode bits. -/
def branchBits (imm : Nat) : Nat :=
  ((imm >>> 12) &&& 1) <<< 31 ||| ((imm >>> 5) &&& 0x3f) <<< 25 |||
  ((imm >>> 1) &&& 0xf) <<< 8 ||| ((imm >>> 11) &&& 1) <<< 7

/-- CB-format immediate bits for C.BNEZ. -/
def compressedBranchBits (imm : Nat) : Nat :=
  ((imm >>> 8) &&& 1) <<< 12 ||| ((imm >>> 3) &&& 3) <<< 10 |||
  ((imm >>> 6) &&& 3) <<< 5 ||| ((imm >>> 1) &&& 3) <<< 3 ||| ((imm >>> 5) &&& 1) <<< 2

def localWord (p : Preset) (site target : Nat) (compressed : Bool) : Nat :=
  if compressed then
    (rawWord (objectBytes p) site 2 &&& 0xe383) ||| compressedBranchBits (target - site)
  else
    (rawWord (objectBytes p) site 4 &&& 0x01fff07f) ||| branchBits (target - site)

structure Placement where
  caller : Addr
  callee : Addr
  upperImmediate : BitVec 20
  lowerImmediate : BitVec 12

/-- The paired signed immediates add up to the aligned callee symbol, whose low
bit JALR clears during execution. -/
def Placement.CallReach (l : Placement) (p : Preset) : Prop :=
  l.caller + BitVec.ofNat 64 (callOffset p) + (l.upperImmediate ++ 0#12).signExtend 64 +
    l.lowerImmediate.signExtend 64 = l.callee

def fetchBytes (p : Preset) : Nat := (objectBytes p).size + 2

def Placement.Valid (l : Placement) (p : Preset) : Prop :=
  RAMWindow l.caller (fetchBytes p) ∧ RAMWindow l.callee (CalleeTrace.fetchTextBytes p) ∧
  l.caller.toNat % 4 = 0 ∧ l.callee.toNat % 4 = 0 ∧
  (l.callee.toNat + CalleeTrace.fetchTextBytes p ≤ l.caller.toNat ∨
    l.caller.toNat + fetchBytes p ≤ l.callee.toNat) ∧ l.CallReach p

/-- Patch only the AUIPC/JALR relocation and internal conditional branches. -/
def linkedByte (p : Preset) (hi : BitVec 20) (lo : BitVec 12) (i : Nat) : BitVec 8 :=
  let site := callOffset p
  if site ≤ i && i < site + 4 then
    (hi ++ 0x097#12).extractLsb' (8 * (i - site)) 8
  else if site + 4 ≤ i && i < site + 8 then
    (lo ++ 0x080e7#20).extractLsb' (8 * (i - site - 4)) 8
  else
    match (localRelocations p).find? (fun (start, _, isCompressed) =>
      start ≤ i && i < start + (if isCompressed then 2 else 4)) with
    | some (start, target, isCompressed) =>
        BitVec.ofNat 8 (localWord p start target isCompressed >>> (8 * (i - start)))
    | none => BitVec.ofNat 8 ((objectBytes p)[i]?.getD 0).toNat

/-- The final fetch can include a halfword following the body's symbol extent.
Its loaded value is unconstrained and is not part of a reachable instruction. -/
def CallerCodePlaced (l : Placement) (p : Preset) (mem : Memory) : Prop :=
  ∀ i < (objectBytes p).size, mem (l.caller + BitVec.ofNat 64 i) =
    linkedByte p l.upperImmediate l.lowerImmediate i

end Lantern.Proofs.RISCV64.lantern_can_builder_cover_bid

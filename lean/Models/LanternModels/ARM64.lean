import Arm64.Trusted.ISA.Semantics
import LanternModels.Image

/-!
ARM64 (`Armv8.0-A`) machine, data-access and relocation model built directly on
the pinned `arm64-semantics` (`Arm64.Trusted.ISA.Semantics`).
-/
namespace Lantern.Models.ARM64

open Arm64

abbrev Address := BitVec 64

/-- A single architectural data memory access performed by an A64 instruction. -/
structure DataAccess where
  write : Bool
  address : BitVec 64
  bytes : Nat
  deriving DecidableEq

/-- Data accesses of an imported A64 instruction at pre-instruction state `s`. -/
def dataAccesses (instruction : Arm64.Instr) (s : Arm64.State) : List DataAccess :=
  match instruction with
  | .ldr _ size _ _ addr => [⟨false, (Arm64.evalAddrMode s addr).1, size.bytes⟩]
  | .str size _ addr => [⟨true, (Arm64.evalAddrMode s addr).1, size.bytes⟩]
  | .ldp w signed _ _ addr =>
      let ea := (Arm64.evalAddrMode s addr).1
      let step : BitVec 64 := if signed then 4#64 else match w with | .W32 => 4#64 | .W64 => 8#64
      let size : Arm64.MemWidth := if signed then .W32 else match w with | .W32 => .W32 | .W64 => .X64
      [⟨false, ea, size.bytes⟩, ⟨false, ea + step, size.bytes⟩]
  | .stp w _ _ addr =>
      let ea := (Arm64.evalAddrMode s addr).1
      let step : BitVec 64 := match w with | .W32 => 4#64 | .W64 => 8#64
      let size : Arm64.MemWidth := match w with | .W32 => .W32 | .W64 => .X64
      [⟨true, ea, size.bytes⟩, ⟨true, ea + step, size.bytes⟩]
  | .ldpSimd sz _ _ addr =>
      let ea := (Arm64.evalAddrMode s addr).1
      let step : BitVec 64 :=
        match sz with | .B8 => 1#64 | .H16 => 2#64 | .S32 => 4#64 | .D64 => 8#64 | .Q128 => 16#64
      [⟨false, ea, sz.bytes⟩, ⟨false, ea + step, sz.bytes⟩]
  | .stpSimd sz _ _ addr =>
      let ea := (Arm64.evalAddrMode s addr).1
      let step : BitVec 64 :=
        match sz with | .B8 => 1#64 | .H16 => 2#64 | .S32 => 4#64 | .D64 => 8#64 | .Q128 => 16#64
      [⟨true, ea, sz.bytes⟩, ⟨true, ea + step, sz.bytes⟩]
  | _ => []

/-- Each byte of a `DataAccess` in address order. -/
def DataAccess.addresses (a : DataAccess) : List Address :=
  (List.range a.bytes).map fun i => a.address + BitVec.ofNat 64 i

/-- The A64 `BL` encoding with a 26-bit signed word displacement. -/
def blWord (imm : BitVec 26) : BitVec 32 := 0b100101#6 ++ imm

/-- The 26-bit displacement for a `BL` at `site` targeting `target`. -/
def callImm (site target : BitVec 64) : BitVec 26 := ((target - site) >>> 2).setWidth 26

/-- The relocated `BL` at `site` reaches `target` exactly. -/
def CallReach (site target : BitVec 64) : Prop :=
  ((callImm site target).signExtend 64) <<< 2 = target - site

/-- `BL` and `BLR`: a subroutine call adding one call-depth level. -/
def isCall : Arm64.Instr → Bool
  | .bl _ => true
  | .blr _ => true
  | _ => false

/-- `RET`: a subroutine return removing one call-depth level. -/
def isReturn : Arm64.Instr → Bool
  | .ret _ => true
  | _ => false

/-- AAPCS64 integer argument register `X i` (`0 ≤ i < 8`) or general register `X i`. -/
def argReg (i : Nat) : Arm64.Reg := Arm64.Reg.gpr (BitVec.ofNat 5 i)

/-- Callee-saved general registers (`X19`..`X29`) per AAPCS64; `X18` is platform-reserved
and must never be clobbered by core code. -/
def isCalleeSaved (k : Nat) : Bool := (19 ≤ k && k ≤ 29) || k == 18

/-- Byte representation of little-endian 32-bit A64 instruction words. -/
def imageBytes (words : List (BitVec 32)) : List UInt8 :=
  words.flatMap fun w => (List.range 4).map fun i => UInt8.ofNat (w.toNat >>> (8 * i))

end Lantern.Models.ARM64

import LanternReference.IsMergeTransitionComplete
import LanternModels.RISCV64.lantern_is_merge_transition_completeImage
import LanternProofs.RISCV64.lantern_all_zero.Execution

/-! Bellatrix wrapper bytes, local branches and signed AUIPC/JALR transfers under --no-relax. -/
namespace Lantern.Proofs.RISCV64.lantern_is_merge_transition_complete

open Lantern.Models Lantern.Models.RISCV64
open Lantern.Models.RISCV64.lantern_is_merge_transition_complete
open Lantern.Proofs.RISCV64.Helpers

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def objectBytes : Preset → ByteArray
  | .mainnet => bytes0
  | .minimal => bytes1

def callSites : Preset → List Nat
  | .mainnet => [0x3a, 0x54, 0x78, 0x92]
  | .minimal => [0x38, 0x52, 0x76, 0x90]

def branches : Preset → List (Nat × Nat × Bool)
  | .mainnet => [(0x44, 0x82, true), (0x5e, 0x82, true), (0x66, 0x82, false), (0x82, 0x9c, true)]
  | .minimal => [(0x42, 0x80, true), (0x5c, 0x80, true), (0x64, 0x80, false), (0x80, 0x9a, true)]

def callWord (off : Nat) : BitVec 32 :=
  0x000080e7#32 ||| (BitVec.ofInt 32 (-64 - (off : Int)) &&& 0xfff#32) <<< 20

def wordLE (word : BitVec 32) : List UInt8 :=
  [UInt8.ofNat word.toNat, UInt8.ofNat (word.toNat >>> 8),
   UInt8.ofNat (word.toNat >>> 16), UInt8.ofNat (word.toNat >>> 24)]

def halfLE (half : Nat) : List UInt8 := [UInt8.ofNat half, UInt8.ofNat (half >>> 8)]

def patchBranch (image : ByteArray) (off dest : Nat) (compressed : Bool) : List UInt8 :=
  let raw := (image.data[off]!).toNat + (image.data[off + 1]!).toNat * 256
  let d := dest - off
  if compressed then
    let imm := ((d >>> 8 &&& 1) <<< 12) ||| ((d >>> 6 &&& 3) <<< 5) |||
      ((d >>> 5 &&& 1) <<< 2) ||| ((d >>> 3 &&& 3) <<< 10) ||| ((d >>> 1 &&& 3) <<< 3)
    halfLE (raw ||| imm)
  else
    let rest := (image.data[off + 2]!).toNat * 65536 + (image.data[off + 3]!).toNat * 16777216
    let imm := ((d >>> 12 &&& 1) <<< 31) ||| ((d >>> 5 &&& 0x3f) <<< 25) |||
      ((d >>> 1 &&& 0xf) <<< 8) ||| ((d >>> 11 &&& 1) <<< 7)
    wordLE (BitVec.ofNat 32 ((raw + rest) ||| imm))

def writePatch (image : Array UInt8) (off : Nat) (xs : List UInt8) : Array UInt8 :=
  xs.zipIdx.foldl (fun acc (x, i) => acc.set! (off + i) x) image

def linkedBytes (p : Preset) : ByteArray :=
  let image := objectBytes p
  let branchImage := (branches p).foldl
    (fun acc (off, dest, compressed) => writePatch acc off (patchBranch image off dest compressed)) image.data
  ⟨(callSites p).foldl (fun acc off =>
    writePatch acc (off + 4) (wordLE (callWord off))) branchImage⟩

def linkedByte (p : Preset) (off : Nat) : BitVec 8 :=
  (linkedBytes p).data[off]!.toBitVec

def leafBase (base : Addr) : Addr := base - 64#64

theorem callTarget (base : Addr) {p : Preset} {off : Nat} (h : off ∈ callSites p) :
    wordAt (linkedByte p) off = 0x00000097#32 ∧
      wordAt (linkedByte p) (off + 4) = callWord off ∧
      base + BitVec.ofNat 64 off + (((callWord off) >>> 20).setWidth 12).signExtend 64 =
        leafBase base := by
  cases p <;> simp only [callSites, List.mem_cons, List.not_mem_nil, or_false] at h <;>
    rcases h with rfl | rfl | rfl | rfl <;>
    refine ⟨by decide, by decide, ?_⟩ <;>
    simp [leafBase, callWord] <;> bv_omega

end Lantern.Proofs.RISCV64.lantern_is_merge_transition_complete

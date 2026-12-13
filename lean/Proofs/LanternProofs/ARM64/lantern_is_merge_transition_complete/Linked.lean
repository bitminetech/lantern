import LanternReference.IsMergeTransitionComplete
import LanternModels.ARM64.lantern_is_merge_transition_completeImage
import LanternProofs.ARM64.lantern_all_zero.Execution

/-! Bellatrix wrapper bytes and the signed ARM64 BL transfers into the linked leaf. -/
namespace Lantern.Proofs.ARM64.lantern_is_merge_transition_complete

open Arm64 Lantern.Models Lantern.Models.ARM64.lantern_is_merge_transition_complete
open Lantern.Reference

set_option maxRecDepth 10000

def objectWords : Preset → Array (BitVec 32)
  | .mainnet => words0
  | .minimal => words1

def objectBytes : Preset → ByteArray
  | .mainnet => bytes0
  | .minimal => bytes1

def callSites : Preset → List Nat
  | .mainnet => [0x48, 0x68, 0x94, 0xb4]
  | .minimal => [0x40, 0x60, 0x8c, 0xac]

def leafBase (base : Address) : Address := base - 64#64

def callDisp (off : Nat) : Address := 0#64 - addr (off + 64)

def callWord (off : Nat) : BitVec 32 :=
  0x94000000#32 ||| (BitVec.ofInt 32 (-(off : Int) / 4 - 16) &&& 0x03ffffff#32)

def linkedWords (p : Preset) : Array (BitVec 32) :=
  (objectWords p).mapIdx fun i word => if (callSites p).contains (4 * i) then callWord (4 * i) else word

def linkedBytes (p : Preset) : ByteArray :=
  ⟨((linkedWords p).toList.flatMap Program.wordToBytesLE |>.map UInt8.ofBitVec).toArray⟩

theorem objectEncoding (p : Preset) :
    ((objectWords p).toList.flatMap Program.wordToBytesLE |>.map UInt8.ofBitVec) =
      (objectBytes p).data.toList := by cases p <;> decide

theorem callTarget (base : Address) {p : Preset} {off : Nat} (h : off ∈ callSites p) :
    Arm64.decode (linkedWords p)[off / 4]! = some (.bl (callDisp off)) ∧
      base + addr off + callDisp off = leafBase base := by
  cases p <;>
    simp only [callSites, List.mem_cons, List.not_mem_nil, or_false] at h <;>
    rcases h with rfl | rfl | rfl | rfl <;>
    constructor <;> first | decide | (simp [leafBase, callDisp, addr]; bv_omega)

end Lantern.Proofs.ARM64.lantern_is_merge_transition_complete

import LanternModels.RISCV64.lantern_node_store_slotImage
import LanternProofs.RISCV64.lantern_app_store_slot.Replay
import LanternReference.NodeStoreSlot

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_node_store_slot

open Lantern.Models Lantern.Models.RISCV64 Lantern.Models.RISCV64.lantern_node_store_slot
open Lantern.Reference Lantern.Reference.NodeStoreSlot
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.SailData

/-- These are the four branch records in the independently extracted node object. -/
theorem branchRelocations : relocations0 =
    [⟨12, ".local+0x4c", "R_RISCV_BRANCH"⟩, ⟨24, ".local+0x4c", "R_RISCV_BRANCH"⟩,
     ⟨56, ".local+0x44", "R_RISCV_BRANCH"⟩, ⟨72, ".local+0x24", "R_RISCV_BRANCH"⟩] := by decide

private def patchedBranch (i : Nat) : Option UInt8 :=
  match i with
  | 15 => some 0x04
  | 25 => some 0x0a
  | 27 => some 0x02
  | 57 => some 0xe6
  | 72 => some 0xe3
  | 73 => some 0x1e
  | 75 => some 0xfc
  | _ => none

/-- Apply the four B-type displacements +64, +52, +12 and −36 to the node object. -/
def linkedImage : ByteArray :=
  ByteArray.mk ((List.range bytes0.size).map fun i => (patchedBranch i).getD bytes0[i]!).toArray

theorem sameImage : linkedImage = lantern_app_store_slot.linkedImage := by decide

def linkedByte (i : Nat) : BitVec 8 :=
  BitVec.ofNat 8 (linkedImage[i]?.getD 0).toNat

theorem sameByte (i : Nat) : linkedByte i = lantern_app_store_slot.linkedByte i := by
  simp only [linkedByte, lantern_app_store_slot.linkedByte, sameImage]

def admitted (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Prop :=
  lantern_app_store_slot.admitted e m a ∧ ∀ i < 88, e.cpu.mem (e.base + addr i) = linkedByte i

theorem admitted_iff (e : Env) (m : Lantern.Reference.Memory) (a : Args) :
    admitted e m a ↔ lantern_app_store_slot.admitted e m a := by
  refine ⟨And.left, fun h => ⟨h, ?_⟩⟩
  have place := h.2.1.placed
  rw [h.1.placed] at place
  intro i hi
  rw [sameByte]
  exact place.loaded i hi

def machine : Lantern.Contract.Machine Args :=
  { lantern_app_store_slot.machine with admissible := admitted }

theorem sameMachine : machine = lantern_app_store_slot.machine := by
  have h : admitted = lantern_app_store_slot.admitted := by
    funext e m a
    exact propext (admitted_iff e m a)
  simp only [machine, h, lantern_app_store_slot.machine]

abbrev stepBound := lantern_app_store_slot.stepBound

/-- Expose the exact node walk, ordered accesses, retired PCs, and the final ABI state. -/
theorem execute (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (ha : admitted e m a) : Nonempty (lantern_app_store_slot.Completed e m a) :=
  lantern_app_store_slot.execute e m a he ha.1

end Lantern.Proofs.RISCV64.lantern_node_store_slot

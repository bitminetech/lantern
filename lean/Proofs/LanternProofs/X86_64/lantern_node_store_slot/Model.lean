import LanternModels.X86_64.lantern_node_store_slotImage
import LanternProofs.X86_64.lantern_app_store_slot.Replay
import LanternReference.NodeStoreSlot

namespace Lantern.Proofs.X86_64.lantern_node_store_slot

open X86 Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_node_store_slot
open Lantern.Reference Lantern.Reference.NodeStoreSlot
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers

/-- Independently extracted node bytes at the same instruction offsets. -/
theorem sameBytes : bytes0 = Lantern.Models.X86_64.lantern_app_store_slot.bytes0 := by decide

def admitted (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Prop :=
  lantern_app_store_slot.admitted e m a ∧
  e.fetch = fetchAt bytes0 lantern_app_store_slot.instrAt e.base ∧
  e.loaded = bytesLoaded bytes0 e.base

theorem admitted_iff (e : Env) (m : Lantern.Reference.Memory) (a : Args) :
    admitted e m a ↔ lantern_app_store_slot.admitted e m a := by
  refine ⟨And.left, fun h => ⟨h, ?_, ?_⟩⟩
  · rw [sameBytes]
    exact h.1.fetch
  · rw [sameBytes]
    exact h.1.loaded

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

end Lantern.Proofs.X86_64.lantern_node_store_slot

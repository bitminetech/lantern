import LanternModels.ARM64.lantern_node_store_slotImage
import LanternProofs.ARM64.lantern_app_store_slot.Replay
import LanternReference.NodeStoreSlot

namespace Lantern.Proofs.ARM64.lantern_node_store_slot

open Arm64 Lantern.Models.ARM64.lantern_node_store_slot
open Lantern.Reference Lantern.Reference.NodeStoreSlot
open Lantern.Proofs.ARM64.Contract


/-- The independently extracted common-object symbol contains the same instructions
    as the app leaf at every executable placement. -/
theorem sameWords : words0 = Lantern.Models.ARM64.lantern_app_store_slot.words0 := by decide

def program (e : Env) : Program := .ofWords e.base words0.toList

theorem sameProgram (e : Env) : program e = lantern_app_store_slot.program e := by
  unfold program lantern_app_store_slot.program
  rw [sameWords]

def admitted (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Prop :=
  lantern_app_store_slot.admitted e m a ∧ e.prog = program e

theorem admitted_iff (e : Env) (m : Lantern.Reference.Memory) (a : Args) :
    admitted e m a ↔ lantern_app_store_slot.admitted e m a :=
  ⟨And.left, fun h => ⟨h, h.1.program.trans (sameProgram e).symm⟩⟩

def machine : Lantern.Contract.Machine Args :=
  { lantern_app_store_slot.machine with admissible := admitted }

theorem sameMachine : machine = lantern_app_store_slot.machine := by
  have h : admitted = lantern_app_store_slot.admitted := by
    funext e m a
    exact propext (admitted_iff e m a)
  simp only [machine, h, lantern_app_store_slot.machine]

abbrev stepBound := lantern_app_store_slot.stepBound

/-- Exposes the exact node walk, ordered accesses, and final register and memory state. -/
theorem execute (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (ha : admitted e m a) : Nonempty (lantern_app_store_slot.Completed e m a) :=
  lantern_app_store_slot.execute e m a he ha.1

end Lantern.Proofs.ARM64.lantern_node_store_slot

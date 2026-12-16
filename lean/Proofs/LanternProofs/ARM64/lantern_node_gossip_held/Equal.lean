import LanternModels.ARM64.lantern_node_gossip_heldImage
import LanternReference.NodeGossipHeld
import LanternProofs.ARM64.RootLookup

namespace Lantern.ARM64.lantern_node_gossip_held

open Lantern.Models.ARM64

theorem same_bytes0 : lantern_node_gossip_held.bytes0.data = lantern_seen_find_block.bytes0.data := by decide
theorem same_words0 : lantern_node_gossip_held.words0 = lantern_seen_find_block.words0 := by decide

abbrev machine := Lantern.ARM64.RootLookup.machine
abbrev stepBound := Lantern.ARM64.RootLookup.stepBound

theorem equal : Lantern.Reference.NodeGossipHeld.spec.Equal .arm64 stepBound machine := by
  intro e m a he ha
  obtain ⟨term,valid⟩ := Lantern.ARM64.RootLookup.equal .seen e m a he ha
  refine ⟨term,?_⟩
  intro f run hrun
  obtain ⟨h,ret⟩ := valid f run hrun
  exact ⟨⟨h.result,h.writes,h.reads,h.unchanged,h.rollback,h.noFailedEffects,
    h.calls,h.stack,h.steps,h.effects⟩,ret⟩

theorem publicTrace : Lantern.Reference.NodeGossipHeld.spec.PublicTrace machine :=
  Lantern.ARM64.RootLookup.publicTrace

theorem controlTrace : Lantern.Reference.RootLookup.ControlTrace .seen machine
    Lantern.ARM64.RootLookup.controlExecution :=
  Lantern.ARM64.RootLookup.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeGossipHeld.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.RootLookup.nonVacuity

end Lantern.ARM64.lantern_node_gossip_held

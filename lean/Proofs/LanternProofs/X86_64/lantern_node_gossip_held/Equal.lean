import LanternModels.X86_64.lantern_node_gossip_heldImage
import LanternReference.NodeGossipHeld
import LanternProofs.X86_64.RootLookup

namespace Lantern.X86_64.lantern_node_gossip_held

open Lantern.Models.X86_64

theorem same_bytes0 : lantern_node_gossip_held.bytes0.data = lantern_seen_find_block.bytes0.data := by decide

abbrev machine := Lantern.X86_64.RootLookup.machine
abbrev stepBound := Lantern.X86_64.RootLookup.stepBound

theorem equal : Lantern.Reference.NodeGossipHeld.spec.Equal .x86_64 stepBound machine := by
  intro e m a he ha
  obtain ⟨term,valid⟩ := Lantern.X86_64.RootLookup.equal .seen e m a he ha
  refine ⟨term,?_⟩
  intro f run hrun
  obtain ⟨h,ret⟩ := valid f run hrun
  exact ⟨⟨h.result,h.writes,h.reads,h.unchanged,h.rollback,h.noFailedEffects,
    h.calls,h.stack,h.steps,h.effects⟩,ret⟩

theorem publicTrace : Lantern.Reference.NodeGossipHeld.spec.PublicTrace machine :=
  Lantern.X86_64.RootLookup.publicTrace

theorem controlTrace : Lantern.Reference.RootLookup.ControlTrace .seen machine
    Lantern.X86_64.RootLookup.controlExecution :=
  Lantern.X86_64.RootLookup.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeGossipHeld.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.RootLookup.nonVacuity

end Lantern.X86_64.lantern_node_gossip_held

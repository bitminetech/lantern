import LanternModels.RISCV64.lantern_node_gossip_heldImage
import LanternReference.NodeGossipHeld
import LanternProofs.RISCV64.RootLookup

noncomputable section

namespace Lantern.RISCV64.lantern_node_gossip_held

open Lantern.Models.RISCV64

theorem same_bytes0 : lantern_node_gossip_held.bytes0.data = lantern_seen_find_block.bytes0.data := by decide
theorem same_relocations0 : lantern_node_gossip_held.relocations0 = lantern_seen_find_block.relocations0 := by decide

abbrev machine := Lantern.RISCV64.RootLookup.machine
abbrev stepBound := Lantern.RISCV64.RootLookup.stepBound

theorem equal : Lantern.Reference.NodeGossipHeld.spec.Equal .riscv64 stepBound machine := by
  intro e m a he ha
  obtain ⟨term,valid⟩ := Lantern.RISCV64.RootLookup.equal .seen e m a he ha
  refine ⟨term,?_⟩
  intro f run hrun
  obtain ⟨h,ret⟩ := valid f run hrun
  exact ⟨⟨h.result,h.writes,h.reads,h.unchanged,h.rollback,h.noFailedEffects,
    h.calls,h.stack,h.steps,h.effects⟩,ret⟩

theorem publicTrace : Lantern.Reference.NodeGossipHeld.spec.PublicTrace machine :=
  Lantern.RISCV64.RootLookup.publicTrace

theorem controlTrace : Lantern.Reference.RootLookup.ControlTrace .seen machine
    Lantern.RISCV64.RootLookup.controlExecution :=
  Lantern.RISCV64.RootLookup.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeGossipHeld.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.RISCV64.RootLookup.nonVacuity

end Lantern.RISCV64.lantern_node_gossip_held

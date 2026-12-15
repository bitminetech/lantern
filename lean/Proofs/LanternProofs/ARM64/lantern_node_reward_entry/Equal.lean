import LanternReference.NodeRewardEntry
import LanternProofs.ARM64.NodeRewardEntry

namespace Lantern.ARM64.lantern_node_reward_entry

abbrev machine := Lantern.ARM64.NodeRewardEntry.machine
abbrev stepBound := Lantern.ARM64.NodeRewardEntry.stepBound

theorem equal : Lantern.Reference.NodeRewardEntry.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.NodeRewardEntry.equal

theorem publicTrace : Lantern.Reference.NodeRewardEntry.spec.PublicTrace machine :=
  Lantern.ARM64.NodeRewardEntry.publicTrace

theorem controlTrace : Lantern.Reference.NodeRewardEntry.ControlTrace machine
    Lantern.ARM64.NodeRewardEntry.controlExecution :=
  Lantern.ARM64.NodeRewardEntry.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeRewardEntry.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.NodeRewardEntry.nonVacuity

end Lantern.ARM64.lantern_node_reward_entry

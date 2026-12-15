import LanternReference.NodeRewardEntry
import LanternProofs.X86_64.NodeRewardEntry

namespace Lantern.X86_64.lantern_node_reward_entry

abbrev machine := Lantern.X86_64.NodeRewardEntry.machine
abbrev stepBound := Lantern.X86_64.NodeRewardEntry.stepBound

theorem equal : Lantern.Reference.NodeRewardEntry.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.NodeRewardEntry.equal

theorem publicTrace : Lantern.Reference.NodeRewardEntry.spec.PublicTrace machine :=
  Lantern.X86_64.NodeRewardEntry.publicTrace

theorem controlTrace : Lantern.Reference.NodeRewardEntry.ControlTrace machine
    Lantern.X86_64.NodeRewardEntry.controlExecution :=
  Lantern.X86_64.NodeRewardEntry.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeRewardEntry.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.NodeRewardEntry.nonVacuity

end Lantern.X86_64.lantern_node_reward_entry

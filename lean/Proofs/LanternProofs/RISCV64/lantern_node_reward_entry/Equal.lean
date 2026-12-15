import LanternReference.NodeRewardEntry
import LanternProofs.RISCV64.NodeRewardEntry

noncomputable section

namespace Lantern.RISCV64.lantern_node_reward_entry

abbrev machine := Lantern.RISCV64.NodeRewardEntry.machine
abbrev stepBound := Lantern.RISCV64.NodeRewardEntry.stepBound

theorem equal : Lantern.Reference.NodeRewardEntry.spec.Equal .riscv64 stepBound machine :=
  Lantern.RISCV64.NodeRewardEntry.equal

theorem publicTrace : Lantern.Reference.NodeRewardEntry.spec.PublicTrace machine :=
  Lantern.RISCV64.NodeRewardEntry.publicTrace

theorem controlTrace : Lantern.Reference.NodeRewardEntry.ControlTrace machine
    Lantern.RISCV64.NodeRewardEntry.controlExecution :=
  Lantern.RISCV64.NodeRewardEntry.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeRewardEntry.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.RISCV64.NodeRewardEntry.nonVacuity

end Lantern.RISCV64.lantern_node_reward_entry

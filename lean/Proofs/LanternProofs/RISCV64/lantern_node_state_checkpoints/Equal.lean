import LanternReference.NodeStateCheckpoints
import LanternProofs.RISCV64.NodeStateCheckpoints

noncomputable section

namespace Lantern.RISCV64.lantern_node_state_checkpoints

abbrev machine := Lantern.RISCV64.NodeStateCheckpoints.machine
abbrev stepBound := Lantern.RISCV64.NodeStateCheckpoints.stepBound

theorem equal : Lantern.Reference.NodeStateCheckpoints.spec.Equal .riscv64 stepBound machine :=
  Lantern.RISCV64.NodeStateCheckpoints.equal

theorem publicTrace : Lantern.Reference.NodeStateCheckpoints.spec.PublicTrace machine :=
  Lantern.RISCV64.NodeStateCheckpoints.publicTrace

theorem controlTrace : Lantern.Reference.NodeStateCheckpoints.ControlTrace machine
    Lantern.RISCV64.NodeStateCheckpoints.controlExecution :=
  Lantern.RISCV64.NodeStateCheckpoints.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeStateCheckpoints.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.RISCV64.NodeStateCheckpoints.nonVacuity

end Lantern.RISCV64.lantern_node_state_checkpoints

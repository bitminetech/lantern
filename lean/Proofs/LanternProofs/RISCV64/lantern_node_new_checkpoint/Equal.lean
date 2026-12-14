import LanternReference.NodeNewCheckpoint
import LanternProofs.RISCV64.NodeNewCheckpoint

noncomputable section

namespace Lantern.RISCV64.lantern_node_new_checkpoint

abbrev machine := Lantern.RISCV64.NodeNewCheckpoint.machine
abbrev stepBound := Lantern.RISCV64.NodeNewCheckpoint.stepBound

theorem equal : Lantern.Reference.NodeNewCheckpoint.spec.Equal .riscv64 stepBound machine :=
  Lantern.RISCV64.NodeNewCheckpoint.equal

theorem publicTrace : Lantern.Reference.NodeNewCheckpoint.spec.PublicTrace machine :=
  Lantern.RISCV64.NodeNewCheckpoint.publicTrace

theorem controlTrace : Lantern.Reference.NodeNewCheckpoint.ControlTrace machine
    Lantern.RISCV64.NodeNewCheckpoint.controlExecution :=
  Lantern.RISCV64.NodeNewCheckpoint.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeNewCheckpoint.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.RISCV64.NodeNewCheckpoint.nonVacuity

end Lantern.RISCV64.lantern_node_new_checkpoint

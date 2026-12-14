import LanternReference.NodeNewCheckpoint
import LanternProofs.ARM64.NodeNewCheckpoint

namespace Lantern.ARM64.lantern_node_new_checkpoint

abbrev machine := Lantern.ARM64.NodeNewCheckpoint.machine
abbrev stepBound := Lantern.ARM64.NodeNewCheckpoint.stepBound

theorem equal : Lantern.Reference.NodeNewCheckpoint.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.NodeNewCheckpoint.equal

theorem publicTrace : Lantern.Reference.NodeNewCheckpoint.spec.PublicTrace machine :=
  Lantern.ARM64.NodeNewCheckpoint.publicTrace

theorem controlTrace : Lantern.Reference.NodeNewCheckpoint.ControlTrace machine
    Lantern.ARM64.NodeNewCheckpoint.controlExecution :=
  Lantern.ARM64.NodeNewCheckpoint.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeNewCheckpoint.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.NodeNewCheckpoint.nonVacuity

end Lantern.ARM64.lantern_node_new_checkpoint

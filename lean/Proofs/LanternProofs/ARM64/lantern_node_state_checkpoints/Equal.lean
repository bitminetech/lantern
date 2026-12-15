import LanternReference.NodeStateCheckpoints
import LanternProofs.ARM64.NodeStateCheckpoints

namespace Lantern.ARM64.lantern_node_state_checkpoints

abbrev machine := Lantern.ARM64.NodeStateCheckpoints.machine
abbrev stepBound := Lantern.ARM64.NodeStateCheckpoints.stepBound

theorem equal : Lantern.Reference.NodeStateCheckpoints.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.NodeStateCheckpoints.equal

theorem publicTrace : Lantern.Reference.NodeStateCheckpoints.spec.PublicTrace machine :=
  Lantern.ARM64.NodeStateCheckpoints.publicTrace

theorem controlTrace : Lantern.Reference.NodeStateCheckpoints.ControlTrace machine
    Lantern.ARM64.NodeStateCheckpoints.controlExecution :=
  Lantern.ARM64.NodeStateCheckpoints.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeStateCheckpoints.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.NodeStateCheckpoints.nonVacuity

end Lantern.ARM64.lantern_node_state_checkpoints

import LanternReference.NodeStateCheckpoints
import LanternProofs.X86_64.NodeStateCheckpoints

namespace Lantern.X86_64.lantern_node_state_checkpoints

abbrev machine := Lantern.X86_64.NodeStateCheckpoints.machine
abbrev stepBound := Lantern.X86_64.NodeStateCheckpoints.stepBound

theorem equal : Lantern.Reference.NodeStateCheckpoints.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.NodeStateCheckpoints.equal

theorem publicTrace : Lantern.Reference.NodeStateCheckpoints.spec.PublicTrace machine :=
  Lantern.X86_64.NodeStateCheckpoints.publicTrace

theorem controlTrace : Lantern.Reference.NodeStateCheckpoints.ControlTrace machine
    Lantern.X86_64.NodeStateCheckpoints.controlExecution :=
  Lantern.X86_64.NodeStateCheckpoints.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeStateCheckpoints.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.NodeStateCheckpoints.nonVacuity

end Lantern.X86_64.lantern_node_state_checkpoints

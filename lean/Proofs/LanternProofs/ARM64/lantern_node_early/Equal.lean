import LanternReference.NodeEarly
import LanternProofs.ARM64.NodeEarly

namespace Lantern.ARM64.lantern_node_early

abbrev machine := Lantern.ARM64.NodeEarly.machine
abbrev stepBound := Lantern.ARM64.NodeEarly.stepBound

theorem equal : Lantern.Reference.NodeEarly.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.NodeEarly.equal

theorem publicTrace : Lantern.Reference.NodeEarly.spec.PublicTrace machine :=
  Lantern.ARM64.NodeEarly.publicTrace

theorem controlTrace : Lantern.Reference.NodeEarly.ControlTrace machine
    Lantern.ARM64.NodeEarly.controlExecution :=
  Lantern.ARM64.NodeEarly.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeEarly.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.NodeEarly.nonVacuity

end Lantern.ARM64.lantern_node_early

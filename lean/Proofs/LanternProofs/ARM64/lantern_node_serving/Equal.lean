import LanternReference.NodeServing
import LanternProofs.ARM64.NodeServing

namespace Lantern.ARM64.lantern_node_serving

abbrev machine := Lantern.ARM64.NodeServing.machine
abbrev stepBound := Lantern.ARM64.NodeServing.stepBound

theorem equal : Lantern.Reference.NodeServing.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.NodeServing.equal

theorem publicTrace : Lantern.Reference.NodeServing.spec.PublicTrace machine :=
  Lantern.ARM64.NodeServing.publicTrace

theorem controlTrace : Lantern.Reference.NodeServing.ControlTrace machine
    Lantern.ARM64.NodeServing.controlExecution :=
  Lantern.ARM64.NodeServing.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeServing.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.NodeServing.nonVacuity

end Lantern.ARM64.lantern_node_serving

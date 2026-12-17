import LanternReference.NodeServe
import LanternProofs.ARM64.NodeServe

namespace Lantern.ARM64.lantern_node_serve

abbrev machine := Lantern.ARM64.NodeServe.machine
abbrev stepBound := Lantern.ARM64.NodeServe.stepBound

theorem equal : Lantern.Reference.NodeServe.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.NodeServe.equal

theorem publicTrace : Lantern.Reference.NodeServe.spec.PublicTrace machine :=
  Lantern.ARM64.NodeServe.publicTrace

theorem controlTrace : Lantern.Reference.NodeServe.ControlTrace machine
    Lantern.ARM64.NodeServe.controlExecution :=
  Lantern.ARM64.NodeServe.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeServe.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.NodeServe.nonVacuity

end Lantern.ARM64.lantern_node_serve

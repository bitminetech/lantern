import LanternReference.NodeChildren
import LanternProofs.ARM64.NodeChildren

namespace Lantern.ARM64.lantern_node_children

abbrev machine := Lantern.ARM64.NodeChildren.machine
abbrev stepBound := Lantern.ARM64.NodeChildren.stepBound

theorem equal : Lantern.Reference.NodeChildren.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.NodeChildren.equal

theorem publicTrace : Lantern.Reference.NodeChildren.spec.PublicTrace machine :=
  Lantern.ARM64.NodeChildren.publicTrace

theorem controlTrace : Lantern.Reference.NodeChildren.ControlTrace machine
    Lantern.ARM64.NodeChildren.controlExecution :=
  Lantern.ARM64.NodeChildren.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeChildren.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.NodeChildren.nonVacuity

end Lantern.ARM64.lantern_node_children

import LanternReference.NodeChildren
import LanternProofs.X86_64.NodeChildren

namespace Lantern.X86_64.lantern_node_children

abbrev machine := Lantern.X86_64.NodeChildren.machine
abbrev stepBound := Lantern.X86_64.NodeChildren.stepBound

theorem equal : Lantern.Reference.NodeChildren.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.NodeChildren.equal

theorem publicTrace : Lantern.Reference.NodeChildren.spec.PublicTrace machine :=
  Lantern.X86_64.NodeChildren.publicTrace

theorem controlTrace : Lantern.Reference.NodeChildren.ControlTrace machine
    Lantern.X86_64.NodeChildren.controlExecution :=
  Lantern.X86_64.NodeChildren.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeChildren.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.NodeChildren.nonVacuity

end Lantern.X86_64.lantern_node_children

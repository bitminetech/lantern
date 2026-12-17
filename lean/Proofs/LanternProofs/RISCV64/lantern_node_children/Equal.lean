import LanternReference.NodeChildren
import LanternProofs.RISCV64.NodeChildren

noncomputable section

namespace Lantern.RISCV64.lantern_node_children

abbrev machine := Lantern.RISCV64.NodeChildren.machine
abbrev stepBound := Lantern.RISCV64.NodeChildren.stepBound

theorem equal : Lantern.Reference.NodeChildren.spec.Equal .riscv64 stepBound machine :=
  Lantern.RISCV64.NodeChildren.equal

theorem publicTrace : Lantern.Reference.NodeChildren.spec.PublicTrace machine :=
  Lantern.RISCV64.NodeChildren.publicTrace

theorem controlTrace : Lantern.Reference.NodeChildren.ControlTrace machine
    Lantern.RISCV64.NodeChildren.controlExecution :=
  Lantern.RISCV64.NodeChildren.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeChildren.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.RISCV64.NodeChildren.nonVacuity

end Lantern.RISCV64.lantern_node_children

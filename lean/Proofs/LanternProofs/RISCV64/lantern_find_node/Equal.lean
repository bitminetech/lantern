import LanternProofs.RISCV64.FindNode

noncomputable section

namespace Lantern.RISCV64.lantern_find_node

abbrev machine := Lantern.RISCV64.FindNode.machine
abbrev stepBound := Lantern.RISCV64.FindNode.stepBound

theorem equal : Lantern.Reference.FindNode.spec.Equal .riscv64 stepBound machine :=
  Lantern.RISCV64.FindNode.equal

theorem publicTrace : Lantern.Reference.FindNode.spec.PublicTrace machine :=
  Lantern.RISCV64.FindNode.publicTrace

theorem controlTrace : Lantern.Reference.FindNode.ControlTrace machine
    Lantern.RISCV64.FindNode.controlExecution :=
  Lantern.RISCV64.FindNode.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.FindNode.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.RISCV64.FindNode.nonVacuity

end Lantern.RISCV64.lantern_find_node

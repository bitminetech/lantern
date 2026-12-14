import LanternReference.NodeColumnCount
import LanternProofs.RISCV64.NodeColumnCount

noncomputable section

namespace Lantern.RISCV64.lantern_node_column_count

abbrev machine := Lantern.RISCV64.NodeColumnCount.machine
abbrev stepBound := Lantern.RISCV64.NodeColumnCount.stepBound

theorem equal : Lantern.Reference.NodeColumnCount.spec.Equal .riscv64 stepBound machine :=
  Lantern.RISCV64.NodeColumnCount.equal

theorem publicTrace : Lantern.Reference.NodeColumnCount.spec.PublicTrace machine :=
  Lantern.RISCV64.NodeColumnCount.publicTrace

theorem controlTrace : Lantern.Reference.NodeColumnCount.ControlTrace machine
    Lantern.RISCV64.NodeColumnCount.controlExecution :=
  Lantern.RISCV64.NodeColumnCount.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeColumnCount.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.RISCV64.NodeColumnCount.nonVacuity

end Lantern.RISCV64.lantern_node_column_count

import LanternReference.NodeColumnCount
import LanternProofs.ARM64.NodeColumnCount

namespace Lantern.ARM64.lantern_node_column_count

abbrev machine := Lantern.ARM64.NodeColumnCount.machine
abbrev stepBound := Lantern.ARM64.NodeColumnCount.stepBound

theorem equal : Lantern.Reference.NodeColumnCount.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.NodeColumnCount.equal

theorem publicTrace : Lantern.Reference.NodeColumnCount.spec.PublicTrace machine :=
  Lantern.ARM64.NodeColumnCount.publicTrace

theorem controlTrace : Lantern.Reference.NodeColumnCount.ControlTrace machine
    Lantern.ARM64.NodeColumnCount.controlExecution :=
  Lantern.ARM64.NodeColumnCount.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeColumnCount.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.NodeColumnCount.nonVacuity

end Lantern.ARM64.lantern_node_column_count

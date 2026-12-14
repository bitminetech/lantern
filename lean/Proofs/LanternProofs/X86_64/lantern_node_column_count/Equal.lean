import LanternReference.NodeColumnCount
import LanternProofs.X86_64.NodeColumnCount

namespace Lantern.X86_64.lantern_node_column_count

abbrev machine := Lantern.X86_64.NodeColumnCount.machine
abbrev stepBound := Lantern.X86_64.NodeColumnCount.stepBound

theorem equal : Lantern.Reference.NodeColumnCount.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.NodeColumnCount.equal

theorem publicTrace : Lantern.Reference.NodeColumnCount.spec.PublicTrace machine :=
  Lantern.X86_64.NodeColumnCount.publicTrace

theorem controlTrace : Lantern.Reference.NodeColumnCount.ControlTrace machine
    Lantern.X86_64.NodeColumnCount.controlExecution :=
  Lantern.X86_64.NodeColumnCount.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeColumnCount.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.NodeColumnCount.nonVacuity

end Lantern.X86_64.lantern_node_column_count

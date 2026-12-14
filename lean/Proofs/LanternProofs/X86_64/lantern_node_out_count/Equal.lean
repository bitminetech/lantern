import LanternReference.NodeOutCount
import LanternProofs.X86_64.NodeOutCount

namespace Lantern.X86_64.lantern_node_out_count

abbrev machine := Lantern.X86_64.NodeOutCount.machine
abbrev stepBound := Lantern.X86_64.NodeOutCount.stepBound

theorem equal : Lantern.Reference.NodeOutCount.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.NodeOutCount.equal

theorem publicTrace : Lantern.Reference.NodeOutCount.spec.PublicTrace machine :=
  Lantern.X86_64.NodeOutCount.publicTrace

theorem controlTrace : Lantern.Reference.NodeOutCount.ControlTrace machine
    Lantern.X86_64.NodeOutCount.controlExecution :=
  Lantern.X86_64.NodeOutCount.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeOutCount.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.NodeOutCount.nonVacuity

end Lantern.X86_64.lantern_node_out_count

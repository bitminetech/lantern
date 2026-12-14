import LanternReference.NodeOutCount
import LanternProofs.ARM64.NodeOutCount

namespace Lantern.ARM64.lantern_node_out_count

abbrev machine := Lantern.ARM64.NodeOutCount.machine
abbrev stepBound := Lantern.ARM64.NodeOutCount.stepBound

theorem equal : Lantern.Reference.NodeOutCount.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.NodeOutCount.equal

theorem publicTrace : Lantern.Reference.NodeOutCount.spec.PublicTrace machine :=
  Lantern.ARM64.NodeOutCount.publicTrace

theorem controlTrace : Lantern.Reference.NodeOutCount.ControlTrace machine
    Lantern.ARM64.NodeOutCount.controlExecution :=
  Lantern.ARM64.NodeOutCount.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeOutCount.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.NodeOutCount.nonVacuity

end Lantern.ARM64.lantern_node_out_count

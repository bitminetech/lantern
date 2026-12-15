import LanternReference.NodeOutConsume
import LanternProofs.ARM64.NodeOutConsume

namespace Lantern.ARM64.lantern_node_out_consume

abbrev machine := Lantern.ARM64.NodeOutConsume.machine
abbrev stepBound := Lantern.ARM64.NodeOutConsume.stepBound

theorem equal : Lantern.Reference.NodeOutConsume.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.NodeOutConsume.equal

theorem publicTrace : Lantern.Reference.NodeOutConsume.spec.PublicTrace machine :=
  Lantern.ARM64.NodeOutConsume.publicTrace

theorem controlTrace : Lantern.Reference.NodeOutConsume.ControlTrace machine
    Lantern.ARM64.NodeOutConsume.controlExecution :=
  Lantern.ARM64.NodeOutConsume.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeOutConsume.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.NodeOutConsume.nonVacuity

end Lantern.ARM64.lantern_node_out_consume

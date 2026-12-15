import LanternReference.NodeNewBlock
import LanternProofs.ARM64.NodeNewBlock

namespace Lantern.ARM64.lantern_node_new_block

abbrev machine := Lantern.ARM64.NodeNewBlock.machine
abbrev stepBound := Lantern.ARM64.NodeNewBlock.stepBound

theorem equal : Lantern.Reference.NodeNewBlock.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.NodeNewBlock.equal

theorem publicTrace : Lantern.Reference.NodeNewBlock.spec.PublicTrace machine :=
  Lantern.ARM64.NodeNewBlock.publicTrace

theorem controlTrace : Lantern.Reference.NodeNewBlock.ControlTrace machine
    Lantern.ARM64.NodeNewBlock.controlExecution :=
  Lantern.ARM64.NodeNewBlock.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeNewBlock.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.NodeNewBlock.nonVacuity

end Lantern.ARM64.lantern_node_new_block

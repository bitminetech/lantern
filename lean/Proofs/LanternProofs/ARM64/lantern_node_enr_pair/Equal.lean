import LanternReference.NodeEnrPair
import LanternProofs.ARM64.NodeEnrPair

namespace Lantern.ARM64.lantern_node_enr_pair

abbrev machine := Lantern.ARM64.NodeEnrPair.machine
abbrev stepBound := Lantern.ARM64.NodeEnrPair.stepBound

theorem equal : Lantern.Reference.NodeEnrPair.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.NodeEnrPair.equal

theorem publicTrace : Lantern.Reference.NodeEnrPair.spec.PublicTrace machine :=
  Lantern.ARM64.NodeEnrPair.publicTrace

theorem controlTrace : Lantern.Reference.NodeEnrPair.ControlTrace machine
    Lantern.ARM64.NodeEnrPair.controlExecution :=
  Lantern.ARM64.NodeEnrPair.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeEnrPair.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.NodeEnrPair.nonVacuity

end Lantern.ARM64.lantern_node_enr_pair

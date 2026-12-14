import LanternReference.NodeFindOpening
import LanternProofs.ARM64.NodeFindOpening

namespace Lantern.ARM64.lantern_node_find_opening

abbrev machine := Lantern.ARM64.NodeFindOpening.machine
abbrev stepBound := Lantern.ARM64.NodeFindOpening.stepBound

theorem equal : Lantern.Reference.NodeFindOpening.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.NodeFindOpening.equal

theorem publicTrace : Lantern.Reference.NodeFindOpening.spec.PublicTrace machine :=
  Lantern.ARM64.NodeFindOpening.publicTrace

theorem controlTrace : Lantern.Reference.NodeFindOpening.ControlTrace machine
    Lantern.ARM64.NodeFindOpening.controlExecution :=
  Lantern.ARM64.NodeFindOpening.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeFindOpening.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.NodeFindOpening.nonVacuity

end Lantern.ARM64.lantern_node_find_opening

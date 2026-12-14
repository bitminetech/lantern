import LanternReference.NodeFreeResponses
import LanternProofs.ARM64.NodeFreeResponses

namespace Lantern.ARM64.lantern_node_free_responses

abbrev machine := Lantern.ARM64.NodeFreeResponses.machine
abbrev stepBound := Lantern.ARM64.NodeFreeResponses.stepBound

theorem equal : Lantern.Reference.NodeFreeResponses.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.NodeFreeResponses.equal

theorem publicTrace : Lantern.Reference.NodeFreeResponses.spec.PublicTrace machine :=
  Lantern.ARM64.NodeFreeResponses.publicTrace

theorem controlTrace : Lantern.Reference.NodeFreeResponses.ControlTrace machine
    Lantern.ARM64.NodeFreeResponses.controlExecution :=
  Lantern.ARM64.NodeFreeResponses.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeFreeResponses.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.NodeFreeResponses.nonVacuity

end Lantern.ARM64.lantern_node_free_responses

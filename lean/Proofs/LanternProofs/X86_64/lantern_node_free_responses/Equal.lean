import LanternReference.NodeFreeResponses
import LanternProofs.X86_64.NodeFreeResponses

namespace Lantern.X86_64.lantern_node_free_responses

abbrev machine := Lantern.X86_64.NodeFreeResponses.machine
abbrev stepBound := Lantern.X86_64.NodeFreeResponses.stepBound

theorem equal : Lantern.Reference.NodeFreeResponses.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.NodeFreeResponses.equal

theorem publicTrace : Lantern.Reference.NodeFreeResponses.spec.PublicTrace machine :=
  Lantern.X86_64.NodeFreeResponses.publicTrace

theorem controlTrace : Lantern.Reference.NodeFreeResponses.ControlTrace machine
    Lantern.X86_64.NodeFreeResponses.controlExecution :=
  Lantern.X86_64.NodeFreeResponses.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeFreeResponses.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.NodeFreeResponses.nonVacuity

end Lantern.X86_64.lantern_node_free_responses

import LanternReference.NodeFreeResponses
import LanternProofs.RISCV64.NodeFreeResponses

noncomputable section

namespace Lantern.RISCV64.lantern_node_free_responses

abbrev machine := Lantern.RISCV64.NodeFreeResponses.machine
abbrev stepBound := Lantern.RISCV64.NodeFreeResponses.stepBound

theorem equal : Lantern.Reference.NodeFreeResponses.spec.Equal .riscv64 stepBound machine :=
  Lantern.RISCV64.NodeFreeResponses.equal

theorem publicTrace : Lantern.Reference.NodeFreeResponses.spec.PublicTrace machine :=
  Lantern.RISCV64.NodeFreeResponses.publicTrace

theorem controlTrace : Lantern.Reference.NodeFreeResponses.ControlTrace machine
    Lantern.RISCV64.NodeFreeResponses.controlExecution :=
  Lantern.RISCV64.NodeFreeResponses.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeFreeResponses.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.RISCV64.NodeFreeResponses.nonVacuity

end Lantern.RISCV64.lantern_node_free_responses

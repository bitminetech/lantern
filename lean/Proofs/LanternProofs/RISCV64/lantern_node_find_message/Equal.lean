import LanternReference.NodeFindMessage
import LanternProofs.RISCV64.NodeFindHandle

noncomputable section

namespace Lantern.RISCV64.lantern_node_find_message

abbrev machine := Lantern.RISCV64.NodeFindHandle.machine
abbrev stepBound := Lantern.RISCV64.NodeFindHandle.stepBound

theorem equal : Lantern.Reference.NodeFindMessage.spec.Equal .riscv64 stepBound machine :=
  Lantern.RISCV64.NodeFindHandle.equal .message

theorem publicTrace : Lantern.Reference.NodeFindMessage.spec.PublicTrace machine :=
  Lantern.RISCV64.NodeFindHandle.publicTrace

theorem controlTrace : Lantern.Reference.NodeFindHandle.ControlTrace .message machine
    Lantern.RISCV64.NodeFindHandle.controlExecution :=
  Lantern.RISCV64.NodeFindHandle.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeFindMessage.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.RISCV64.NodeFindHandle.nonVacuity

end Lantern.RISCV64.lantern_node_find_message

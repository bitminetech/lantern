import LanternReference.NodeFindMessage
import LanternProofs.X86_64.NodeFindHandle

namespace Lantern.X86_64.lantern_node_find_message

abbrev machine := Lantern.X86_64.NodeFindHandle.machine
abbrev stepBound := Lantern.X86_64.NodeFindHandle.stepBound

theorem equal : Lantern.Reference.NodeFindMessage.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.NodeFindHandle.equal .message

theorem publicTrace : Lantern.Reference.NodeFindMessage.spec.PublicTrace machine :=
  Lantern.X86_64.NodeFindHandle.publicTrace

theorem controlTrace : Lantern.Reference.NodeFindHandle.ControlTrace .message machine
    Lantern.X86_64.NodeFindHandle.controlExecution :=
  Lantern.X86_64.NodeFindHandle.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeFindMessage.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.NodeFindHandle.nonVacuity

end Lantern.X86_64.lantern_node_find_message

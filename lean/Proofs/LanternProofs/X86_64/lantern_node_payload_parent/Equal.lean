import LanternReference.NodePayloadParent
import LanternProofs.X86_64.NodePayloadParent

namespace Lantern.X86_64.lantern_node_payload_parent

abbrev machine := Lantern.X86_64.NodePayloadParent.machine
abbrev stepBound := Lantern.X86_64.NodePayloadParent.stepBound

theorem equal : Lantern.Reference.NodePayloadParent.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.NodePayloadParent.equal

theorem publicTrace : Lantern.Reference.NodePayloadParent.spec.PublicTrace machine :=
  Lantern.X86_64.NodePayloadParent.publicTrace

theorem controlTrace : Lantern.Reference.NodePayloadParent.ControlTrace machine
    Lantern.X86_64.NodePayloadParent.controlExecution :=
  Lantern.X86_64.NodePayloadParent.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodePayloadParent.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.NodePayloadParent.nonVacuity

end Lantern.X86_64.lantern_node_payload_parent

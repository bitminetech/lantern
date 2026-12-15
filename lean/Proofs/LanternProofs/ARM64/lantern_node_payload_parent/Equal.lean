import LanternReference.NodePayloadParent
import LanternProofs.ARM64.NodePayloadParent

namespace Lantern.ARM64.lantern_node_payload_parent

abbrev machine := Lantern.ARM64.NodePayloadParent.machine
abbrev stepBound := Lantern.ARM64.NodePayloadParent.stepBound

theorem equal : Lantern.Reference.NodePayloadParent.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.NodePayloadParent.equal

theorem publicTrace : Lantern.Reference.NodePayloadParent.spec.PublicTrace machine :=
  Lantern.ARM64.NodePayloadParent.publicTrace

theorem controlTrace : Lantern.Reference.NodePayloadParent.ControlTrace machine
    Lantern.ARM64.NodePayloadParent.controlExecution :=
  Lantern.ARM64.NodePayloadParent.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodePayloadParent.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.NodePayloadParent.nonVacuity

end Lantern.ARM64.lantern_node_payload_parent

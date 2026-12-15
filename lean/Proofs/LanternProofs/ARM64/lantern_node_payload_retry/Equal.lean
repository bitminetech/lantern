import LanternReference.NodePayloadRetry
import LanternProofs.ARM64.NodePayloadRetry

namespace Lantern.ARM64.lantern_node_payload_retry

abbrev machine := Lantern.ARM64.NodePayloadRetry.machine
abbrev stepBound := Lantern.ARM64.NodePayloadRetry.stepBound

theorem equal : Lantern.Reference.NodePayloadRetry.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.NodePayloadRetry.equal

theorem publicTrace : Lantern.Reference.NodePayloadRetry.spec.PublicTrace machine :=
  Lantern.ARM64.NodePayloadRetry.publicTrace

theorem controlTrace : Lantern.Reference.NodePayloadRetry.ControlTrace machine
    Lantern.ARM64.NodePayloadRetry.controlExecution :=
  Lantern.ARM64.NodePayloadRetry.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodePayloadRetry.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.NodePayloadRetry.nonVacuity

end Lantern.ARM64.lantern_node_payload_retry

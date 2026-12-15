import LanternReference.NodePayloadRetry
import LanternProofs.X86_64.NodePayloadRetry

namespace Lantern.X86_64.lantern_node_payload_retry

abbrev machine := Lantern.X86_64.NodePayloadRetry.machine
abbrev stepBound := Lantern.X86_64.NodePayloadRetry.stepBound

theorem equal : Lantern.Reference.NodePayloadRetry.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.NodePayloadRetry.equal

theorem publicTrace : Lantern.Reference.NodePayloadRetry.spec.PublicTrace machine :=
  Lantern.X86_64.NodePayloadRetry.publicTrace

theorem controlTrace : Lantern.Reference.NodePayloadRetry.ControlTrace machine
    Lantern.X86_64.NodePayloadRetry.controlExecution :=
  Lantern.X86_64.NodePayloadRetry.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodePayloadRetry.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.NodePayloadRetry.nonVacuity

end Lantern.X86_64.lantern_node_payload_retry

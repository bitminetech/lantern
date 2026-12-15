import LanternReference.NodePayloadRetry
import LanternProofs.RISCV64.NodePayloadRetry

noncomputable section

namespace Lantern.RISCV64.lantern_node_payload_retry

abbrev machine := Lantern.RISCV64.NodePayloadRetry.machine
abbrev stepBound := Lantern.RISCV64.NodePayloadRetry.stepBound

theorem equal : Lantern.Reference.NodePayloadRetry.spec.Equal .riscv64 stepBound machine :=
  Lantern.RISCV64.NodePayloadRetry.equal

theorem publicTrace : Lantern.Reference.NodePayloadRetry.spec.PublicTrace machine :=
  Lantern.RISCV64.NodePayloadRetry.publicTrace

theorem controlTrace : Lantern.Reference.NodePayloadRetry.ControlTrace machine
    Lantern.RISCV64.NodePayloadRetry.controlExecution :=
  Lantern.RISCV64.NodePayloadRetry.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodePayloadRetry.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.RISCV64.NodePayloadRetry.nonVacuity

end Lantern.RISCV64.lantern_node_payload_retry

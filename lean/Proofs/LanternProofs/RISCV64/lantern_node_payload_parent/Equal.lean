import LanternReference.NodePayloadParent
import LanternProofs.RISCV64.NodePayloadParent

noncomputable section

namespace Lantern.RISCV64.lantern_node_payload_parent

abbrev machine := Lantern.RISCV64.NodePayloadParent.machine
abbrev stepBound := Lantern.RISCV64.NodePayloadParent.stepBound

theorem equal : Lantern.Reference.NodePayloadParent.spec.Equal .riscv64 stepBound machine :=
  Lantern.RISCV64.NodePayloadParent.equal

theorem publicTrace : Lantern.Reference.NodePayloadParent.spec.PublicTrace machine :=
  Lantern.RISCV64.NodePayloadParent.publicTrace

theorem controlTrace : Lantern.Reference.NodePayloadParent.ControlTrace machine
    Lantern.RISCV64.NodePayloadParent.controlExecution :=
  Lantern.RISCV64.NodePayloadParent.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodePayloadParent.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.RISCV64.NodePayloadParent.nonVacuity

end Lantern.RISCV64.lantern_node_payload_parent

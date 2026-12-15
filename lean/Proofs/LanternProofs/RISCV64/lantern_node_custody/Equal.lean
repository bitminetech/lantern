import LanternReference.NodeCustody
import LanternProofs.RISCV64.NodeCustody

noncomputable section

namespace Lantern.RISCV64.lantern_node_custody

abbrev machine := Lantern.RISCV64.NodeCustody.machine
abbrev stepBound := Lantern.RISCV64.NodeCustody.stepBound

theorem equal : Lantern.Reference.NodeCustody.spec.Equal .riscv64 stepBound machine :=
  Lantern.RISCV64.NodeCustody.equal

theorem publicTrace : Lantern.Reference.NodeCustody.spec.PublicTrace machine :=
  Lantern.RISCV64.NodeCustody.publicTrace

theorem controlTrace : Lantern.Reference.NodeCustody.ControlTrace machine
    Lantern.RISCV64.NodeCustody.controlExecution :=
  Lantern.RISCV64.NodeCustody.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeCustody.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.RISCV64.NodeCustody.nonVacuity

end Lantern.RISCV64.lantern_node_custody

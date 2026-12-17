import LanternReference.NodeCustodyDue
import LanternProofs.RISCV64.NodeCustodyDue

noncomputable section

namespace Lantern.RISCV64.lantern_node_custody_due

abbrev machine := Lantern.RISCV64.NodeCustodyDue.machine
abbrev stepBound := Lantern.RISCV64.NodeCustodyDue.stepBound

theorem equal : Lantern.Reference.NodeCustodyDue.spec.Equal .riscv64 stepBound machine :=
  Lantern.RISCV64.NodeCustodyDue.equal

theorem publicTrace : Lantern.Reference.NodeCustodyDue.spec.PublicTrace machine :=
  Lantern.RISCV64.NodeCustodyDue.publicTrace

theorem controlTrace : Lantern.Reference.NodeCustodyDue.ControlTrace machine
    Lantern.RISCV64.NodeCustodyDue.controlExecution :=
  Lantern.RISCV64.NodeCustodyDue.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeCustodyDue.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.RISCV64.NodeCustodyDue.nonVacuity

end Lantern.RISCV64.lantern_node_custody_due

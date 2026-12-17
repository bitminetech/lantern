import LanternReference.NodeCustodyDue
import LanternProofs.ARM64.NodeCustodyDue

namespace Lantern.ARM64.lantern_node_custody_due

abbrev machine := Lantern.ARM64.NodeCustodyDue.machine
abbrev stepBound := Lantern.ARM64.NodeCustodyDue.stepBound

theorem equal : Lantern.Reference.NodeCustodyDue.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.NodeCustodyDue.equal

theorem publicTrace : Lantern.Reference.NodeCustodyDue.spec.PublicTrace machine :=
  Lantern.ARM64.NodeCustodyDue.publicTrace

theorem controlTrace : Lantern.Reference.NodeCustodyDue.ControlTrace machine
    Lantern.ARM64.NodeCustodyDue.controlExecution :=
  Lantern.ARM64.NodeCustodyDue.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeCustodyDue.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.NodeCustodyDue.nonVacuity

end Lantern.ARM64.lantern_node_custody_due

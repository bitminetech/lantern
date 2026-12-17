import LanternReference.NodeCustodyDue
import LanternProofs.X86_64.NodeCustodyDue

namespace Lantern.X86_64.lantern_node_custody_due

abbrev machine := Lantern.X86_64.NodeCustodyDue.machine
abbrev stepBound := Lantern.X86_64.NodeCustodyDue.stepBound

theorem equal : Lantern.Reference.NodeCustodyDue.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.NodeCustodyDue.equal

theorem publicTrace : Lantern.Reference.NodeCustodyDue.spec.PublicTrace machine :=
  Lantern.X86_64.NodeCustodyDue.publicTrace

theorem controlTrace : Lantern.Reference.NodeCustodyDue.ControlTrace machine
    Lantern.X86_64.NodeCustodyDue.controlExecution :=
  Lantern.X86_64.NodeCustodyDue.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeCustodyDue.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.NodeCustodyDue.nonVacuity

end Lantern.X86_64.lantern_node_custody_due

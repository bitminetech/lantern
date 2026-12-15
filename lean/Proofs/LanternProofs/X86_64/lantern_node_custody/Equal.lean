import LanternReference.NodeCustody
import LanternProofs.X86_64.NodeCustody

namespace Lantern.X86_64.lantern_node_custody

abbrev machine := Lantern.X86_64.NodeCustody.machine
abbrev stepBound := Lantern.X86_64.NodeCustody.stepBound

theorem equal : Lantern.Reference.NodeCustody.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.NodeCustody.equal

theorem publicTrace : Lantern.Reference.NodeCustody.spec.PublicTrace machine :=
  Lantern.X86_64.NodeCustody.publicTrace

theorem controlTrace : Lantern.Reference.NodeCustody.ControlTrace machine
    Lantern.X86_64.NodeCustody.controlExecution :=
  Lantern.X86_64.NodeCustody.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeCustody.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.NodeCustody.nonVacuity

end Lantern.X86_64.lantern_node_custody

import LanternReference.NodeCustody
import LanternProofs.ARM64.NodeCustody

namespace Lantern.ARM64.lantern_node_custody

abbrev machine := Lantern.ARM64.NodeCustody.machine
abbrev stepBound := Lantern.ARM64.NodeCustody.stepBound

theorem equal : Lantern.Reference.NodeCustody.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.NodeCustody.equal

theorem publicTrace : Lantern.Reference.NodeCustody.spec.PublicTrace machine :=
  Lantern.ARM64.NodeCustody.publicTrace

theorem controlTrace : Lantern.Reference.NodeCustody.ControlTrace machine
    Lantern.ARM64.NodeCustody.controlExecution :=
  Lantern.ARM64.NodeCustody.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeCustody.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.NodeCustody.nonVacuity

end Lantern.ARM64.lantern_node_custody

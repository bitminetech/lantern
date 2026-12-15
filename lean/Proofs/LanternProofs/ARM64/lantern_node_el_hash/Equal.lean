import LanternReference.NodeElHash
import LanternProofs.ARM64.NodeElHash

namespace Lantern.ARM64.lantern_node_el_hash

abbrev machine := Lantern.ARM64.NodeElHash.machine
abbrev stepBound := Lantern.ARM64.NodeElHash.stepBound

theorem equal : Lantern.Reference.NodeElHash.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.NodeElHash.equal

theorem publicTrace : Lantern.Reference.NodeElHash.spec.PublicTrace machine :=
  Lantern.ARM64.NodeElHash.publicTrace

theorem controlTrace : Lantern.Reference.NodeElHash.ControlTrace machine
    Lantern.ARM64.NodeElHash.controlExecution :=
  Lantern.ARM64.NodeElHash.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeElHash.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.NodeElHash.nonVacuity

end Lantern.ARM64.lantern_node_el_hash

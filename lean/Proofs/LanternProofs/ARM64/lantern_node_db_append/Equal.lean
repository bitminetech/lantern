import LanternReference.NodeDbAppend
import LanternProofs.ARM64.NodeDbAppend

namespace Lantern.ARM64.lantern_node_db_append

abbrev machine := Lantern.ARM64.NodeDbAppend.machine
abbrev stepBound := Lantern.ARM64.NodeDbAppend.stepBound

theorem equal : Lantern.Reference.NodeDbAppend.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.NodeDbAppend.equal

theorem publicTrace : Lantern.Reference.NodeDbAppend.spec.PublicTrace machine :=
  Lantern.ARM64.NodeDbAppend.publicTrace

theorem controlTrace : Lantern.Reference.NodeDbAppend.ControlTrace machine
    Lantern.ARM64.NodeDbAppend.controlExecution :=
  Lantern.ARM64.NodeDbAppend.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeDbAppend.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.NodeDbAppend.nonVacuity

end Lantern.ARM64.lantern_node_db_append

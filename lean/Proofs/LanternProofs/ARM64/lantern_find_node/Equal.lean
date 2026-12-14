import LanternProofs.ARM64.FindNode

namespace Lantern.ARM64.lantern_find_node

abbrev machine := Lantern.ARM64.FindNode.machine
abbrev stepBound := Lantern.ARM64.FindNode.stepBound

theorem equal : Lantern.Reference.FindNode.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.FindNode.equal

theorem publicTrace : Lantern.Reference.FindNode.spec.PublicTrace machine :=
  Lantern.ARM64.FindNode.publicTrace

theorem controlTrace : Lantern.Reference.FindNode.ControlTrace machine
    Lantern.ARM64.FindNode.controlExecution :=
  Lantern.ARM64.FindNode.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.FindNode.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.FindNode.nonVacuity

end Lantern.ARM64.lantern_find_node

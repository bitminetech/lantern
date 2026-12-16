import LanternReference.NodeColumnsHeld
import LanternProofs.ARM64.NodeColumnsHeld

namespace Lantern.ARM64.lantern_node_columns_held

abbrev machine := Lantern.ARM64.NodeColumnsHeld.machine
abbrev stepBound := Lantern.ARM64.NodeColumnsHeld.stepBound

theorem equal : Lantern.Reference.NodeColumnsHeld.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.NodeColumnsHeld.equal

theorem publicTrace : Lantern.Reference.NodeColumnsHeld.spec.PublicTrace machine :=
  Lantern.ARM64.NodeColumnsHeld.publicTrace

theorem controlTrace : Lantern.Reference.NodeColumnsHeld.ControlTrace machine
    Lantern.ARM64.NodeColumnsHeld.controlExecution :=
  Lantern.ARM64.NodeColumnsHeld.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeColumnsHeld.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.NodeColumnsHeld.nonVacuity

end Lantern.ARM64.lantern_node_columns_held

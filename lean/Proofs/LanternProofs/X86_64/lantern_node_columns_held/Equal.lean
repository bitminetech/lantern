import LanternReference.NodeColumnsHeld
import LanternProofs.X86_64.NodeColumnsHeld

namespace Lantern.X86_64.lantern_node_columns_held

abbrev machine := Lantern.X86_64.NodeColumnsHeld.machine
abbrev stepBound := Lantern.X86_64.NodeColumnsHeld.stepBound

theorem equal : Lantern.Reference.NodeColumnsHeld.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.NodeColumnsHeld.equal

theorem publicTrace : Lantern.Reference.NodeColumnsHeld.spec.PublicTrace machine :=
  Lantern.X86_64.NodeColumnsHeld.publicTrace

theorem controlTrace : Lantern.Reference.NodeColumnsHeld.ControlTrace machine
    Lantern.X86_64.NodeColumnsHeld.controlExecution :=
  Lantern.X86_64.NodeColumnsHeld.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeColumnsHeld.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.NodeColumnsHeld.nonVacuity

end Lantern.X86_64.lantern_node_columns_held

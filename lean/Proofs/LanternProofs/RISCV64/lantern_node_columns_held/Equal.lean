import LanternReference.NodeColumnsHeld
import LanternProofs.RISCV64.NodeColumnsHeld

noncomputable section

namespace Lantern.RISCV64.lantern_node_columns_held

abbrev machine := Lantern.RISCV64.NodeColumnsHeld.machine
abbrev stepBound := Lantern.RISCV64.NodeColumnsHeld.stepBound

theorem equal : Lantern.Reference.NodeColumnsHeld.spec.Equal .riscv64 stepBound machine :=
  Lantern.RISCV64.NodeColumnsHeld.equal

theorem publicTrace : Lantern.Reference.NodeColumnsHeld.spec.PublicTrace machine :=
  Lantern.RISCV64.NodeColumnsHeld.publicTrace

theorem controlTrace : Lantern.Reference.NodeColumnsHeld.ControlTrace machine
    Lantern.RISCV64.NodeColumnsHeld.controlExecution :=
  Lantern.RISCV64.NodeColumnsHeld.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeColumnsHeld.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.RISCV64.NodeColumnsHeld.nonVacuity

end Lantern.RISCV64.lantern_node_columns_held

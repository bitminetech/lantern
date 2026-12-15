import LanternReference.NodeWindow
import LanternProofs.RISCV64.NodeWindow

noncomputable section

namespace Lantern.RISCV64.lantern_node_window

abbrev machine := Lantern.RISCV64.NodeWindow.machine
abbrev stepBound := Lantern.RISCV64.NodeWindow.stepBound

theorem equal : Lantern.Reference.NodeWindow.spec.Equal .riscv64 stepBound machine :=
  Lantern.RISCV64.NodeWindow.equal

theorem publicTrace : Lantern.Reference.NodeWindow.spec.PublicTrace machine :=
  Lantern.RISCV64.NodeWindow.publicTrace

theorem controlTrace : Lantern.Reference.NodeWindow.ControlTrace machine
    Lantern.RISCV64.NodeWindow.controlExecution :=
  Lantern.RISCV64.NodeWindow.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeWindow.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.RISCV64.NodeWindow.nonVacuity

end Lantern.RISCV64.lantern_node_window

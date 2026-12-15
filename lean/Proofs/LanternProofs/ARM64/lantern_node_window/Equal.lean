import LanternReference.NodeWindow
import LanternProofs.ARM64.NodeWindow

namespace Lantern.ARM64.lantern_node_window

abbrev machine := Lantern.ARM64.NodeWindow.machine
abbrev stepBound := Lantern.ARM64.NodeWindow.stepBound

theorem equal : Lantern.Reference.NodeWindow.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.NodeWindow.equal

theorem publicTrace : Lantern.Reference.NodeWindow.spec.PublicTrace machine :=
  Lantern.ARM64.NodeWindow.publicTrace

theorem controlTrace : Lantern.Reference.NodeWindow.ControlTrace machine
    Lantern.ARM64.NodeWindow.controlExecution :=
  Lantern.ARM64.NodeWindow.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeWindow.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.NodeWindow.nonVacuity

end Lantern.ARM64.lantern_node_window

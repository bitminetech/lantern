import LanternReference.NodeWindow
import LanternProofs.X86_64.NodeWindow

namespace Lantern.X86_64.lantern_node_window

abbrev machine := Lantern.X86_64.NodeWindow.machine
abbrev stepBound := Lantern.X86_64.NodeWindow.stepBound

theorem equal : Lantern.Reference.NodeWindow.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.NodeWindow.equal

theorem publicTrace : Lantern.Reference.NodeWindow.spec.PublicTrace machine :=
  Lantern.X86_64.NodeWindow.publicTrace

theorem controlTrace : Lantern.Reference.NodeWindow.ControlTrace machine
    Lantern.X86_64.NodeWindow.controlExecution :=
  Lantern.X86_64.NodeWindow.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeWindow.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.NodeWindow.nonVacuity

end Lantern.X86_64.lantern_node_window

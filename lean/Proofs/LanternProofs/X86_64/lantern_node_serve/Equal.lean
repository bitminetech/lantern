import LanternReference.NodeServe
import LanternProofs.X86_64.NodeServe

namespace Lantern.X86_64.lantern_node_serve

abbrev machine := Lantern.X86_64.NodeServe.machine
abbrev stepBound := Lantern.X86_64.NodeServe.stepBound

theorem equal : Lantern.Reference.NodeServe.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.NodeServe.equal

theorem publicTrace : Lantern.Reference.NodeServe.spec.PublicTrace machine :=
  Lantern.X86_64.NodeServe.publicTrace

theorem controlTrace : Lantern.Reference.NodeServe.ControlTrace machine
    Lantern.X86_64.NodeServe.controlExecution :=
  Lantern.X86_64.NodeServe.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeServe.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.NodeServe.nonVacuity

end Lantern.X86_64.lantern_node_serve

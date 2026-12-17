import LanternReference.NodeEarly
import LanternProofs.X86_64.NodeEarly

namespace Lantern.X86_64.lantern_node_early

abbrev machine := Lantern.X86_64.NodeEarly.machine
abbrev stepBound := Lantern.X86_64.NodeEarly.stepBound

theorem equal : Lantern.Reference.NodeEarly.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.NodeEarly.equal

theorem publicTrace : Lantern.Reference.NodeEarly.spec.PublicTrace machine :=
  Lantern.X86_64.NodeEarly.publicTrace

theorem controlTrace : Lantern.Reference.NodeEarly.ControlTrace machine
    Lantern.X86_64.NodeEarly.controlExecution :=
  Lantern.X86_64.NodeEarly.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeEarly.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.NodeEarly.nonVacuity

end Lantern.X86_64.lantern_node_early

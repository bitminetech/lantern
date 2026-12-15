import LanternReference.NodeServing
import LanternProofs.X86_64.NodeServing

namespace Lantern.X86_64.lantern_node_serving

abbrev machine := Lantern.X86_64.NodeServing.machine
abbrev stepBound := Lantern.X86_64.NodeServing.stepBound

theorem equal : Lantern.Reference.NodeServing.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.NodeServing.equal

theorem publicTrace : Lantern.Reference.NodeServing.spec.PublicTrace machine :=
  Lantern.X86_64.NodeServing.publicTrace

theorem controlTrace : Lantern.Reference.NodeServing.ControlTrace machine
    Lantern.X86_64.NodeServing.controlExecution :=
  Lantern.X86_64.NodeServing.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeServing.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.NodeServing.nonVacuity

end Lantern.X86_64.lantern_node_serving

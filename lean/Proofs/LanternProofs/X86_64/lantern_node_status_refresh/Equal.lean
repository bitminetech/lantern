import LanternReference.NodeStatusRefresh
import LanternProofs.X86_64.NodeStatusRefresh

namespace Lantern.X86_64.lantern_node_status_refresh

abbrev machine := Lantern.X86_64.NodeStatusRefresh.machine
abbrev stepBound := Lantern.X86_64.NodeStatusRefresh.stepBound

theorem equal : Lantern.Reference.NodeStatusRefresh.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.NodeStatusRefresh.equal

theorem publicTrace : Lantern.Reference.NodeStatusRefresh.spec.PublicTrace machine :=
  Lantern.X86_64.NodeStatusRefresh.publicTrace

theorem controlTrace : Lantern.Reference.NodeStatusRefresh.ControlTrace machine
    Lantern.X86_64.NodeStatusRefresh.controlExecution :=
  Lantern.X86_64.NodeStatusRefresh.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeStatusRefresh.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.NodeStatusRefresh.nonVacuity

end Lantern.X86_64.lantern_node_status_refresh

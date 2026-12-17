import LanternReference.NodeStatusRefresh
import LanternProofs.ARM64.NodeStatusRefresh

namespace Lantern.ARM64.lantern_node_status_refresh

abbrev machine := Lantern.ARM64.NodeStatusRefresh.machine
abbrev stepBound := Lantern.ARM64.NodeStatusRefresh.stepBound

theorem equal : Lantern.Reference.NodeStatusRefresh.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.NodeStatusRefresh.equal

theorem publicTrace : Lantern.Reference.NodeStatusRefresh.spec.PublicTrace machine :=
  Lantern.ARM64.NodeStatusRefresh.publicTrace

theorem controlTrace : Lantern.Reference.NodeStatusRefresh.ControlTrace machine
    Lantern.ARM64.NodeStatusRefresh.controlExecution :=
  Lantern.ARM64.NodeStatusRefresh.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeStatusRefresh.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.NodeStatusRefresh.nonVacuity

end Lantern.ARM64.lantern_node_status_refresh

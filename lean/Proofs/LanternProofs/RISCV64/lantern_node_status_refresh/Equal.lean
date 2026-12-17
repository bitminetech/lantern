import LanternReference.NodeStatusRefresh
import LanternProofs.RISCV64.NodeStatusRefresh

noncomputable section

namespace Lantern.RISCV64.lantern_node_status_refresh

abbrev machine := Lantern.RISCV64.NodeStatusRefresh.machine
abbrev stepBound := Lantern.RISCV64.NodeStatusRefresh.stepBound

theorem equal : Lantern.Reference.NodeStatusRefresh.spec.Equal .riscv64 stepBound machine :=
  Lantern.RISCV64.NodeStatusRefresh.equal

theorem publicTrace : Lantern.Reference.NodeStatusRefresh.spec.PublicTrace machine :=
  Lantern.RISCV64.NodeStatusRefresh.publicTrace

theorem controlTrace : Lantern.Reference.NodeStatusRefresh.ControlTrace machine
    Lantern.RISCV64.NodeStatusRefresh.controlExecution :=
  Lantern.RISCV64.NodeStatusRefresh.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeStatusRefresh.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.RISCV64.NodeStatusRefresh.nonVacuity

end Lantern.RISCV64.lantern_node_status_refresh

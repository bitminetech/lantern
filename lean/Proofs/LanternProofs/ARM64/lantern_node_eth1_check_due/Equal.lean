import LanternReference.NodeEth1CheckDue
import LanternProofs.ARM64.NodeEth1CheckDue

namespace Lantern.ARM64.lantern_node_eth1_check_due

abbrev machine := Lantern.ARM64.NodeEth1CheckDue.machine
abbrev stepBound := Lantern.ARM64.NodeEth1CheckDue.stepBound

theorem equal : Lantern.Reference.NodeEth1CheckDue.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.NodeEth1CheckDue.equal

theorem publicTrace : Lantern.Reference.NodeEth1CheckDue.spec.PublicTrace machine :=
  Lantern.ARM64.NodeEth1CheckDue.publicTrace

theorem controlTrace : Lantern.Reference.NodeEth1CheckDue.ControlTrace machine
    Lantern.ARM64.NodeEth1CheckDue.controlExecution :=
  Lantern.ARM64.NodeEth1CheckDue.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeEth1CheckDue.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.NodeEth1CheckDue.nonVacuity

end Lantern.ARM64.lantern_node_eth1_check_due

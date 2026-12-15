import LanternReference.NodeEth1Period
import LanternProofs.ARM64.NodeEth1Period

namespace Lantern.ARM64.lantern_node_eth1_period

abbrev machine := Lantern.ARM64.NodeEth1Period.machine
abbrev stepBound := Lantern.ARM64.NodeEth1Period.stepBound

theorem equal : Lantern.Reference.NodeEth1Period.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.NodeEth1Period.equal

theorem publicTrace : Lantern.Reference.NodeEth1Period.spec.PublicTrace machine :=
  Lantern.ARM64.NodeEth1Period.publicTrace

theorem controlTrace : Lantern.Reference.NodeEth1Period.ControlTrace machine
    Lantern.ARM64.NodeEth1Period.controlExecution :=
  Lantern.ARM64.NodeEth1Period.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeEth1Period.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.NodeEth1Period.nonVacuity

end Lantern.ARM64.lantern_node_eth1_period

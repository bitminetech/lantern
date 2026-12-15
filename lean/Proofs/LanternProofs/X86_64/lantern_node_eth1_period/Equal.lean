import LanternReference.NodeEth1Period
import LanternProofs.X86_64.NodeEth1Period

namespace Lantern.X86_64.lantern_node_eth1_period

abbrev machine := Lantern.X86_64.NodeEth1Period.machine
abbrev stepBound := Lantern.X86_64.NodeEth1Period.stepBound

theorem equal : Lantern.Reference.NodeEth1Period.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.NodeEth1Period.equal

theorem publicTrace : Lantern.Reference.NodeEth1Period.spec.PublicTrace machine :=
  Lantern.X86_64.NodeEth1Period.publicTrace

theorem controlTrace : Lantern.Reference.NodeEth1Period.ControlTrace machine
    Lantern.X86_64.NodeEth1Period.controlExecution :=
  Lantern.X86_64.NodeEth1Period.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeEth1Period.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.NodeEth1Period.nonVacuity

end Lantern.X86_64.lantern_node_eth1_period

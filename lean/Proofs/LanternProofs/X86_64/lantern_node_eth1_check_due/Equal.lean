import LanternReference.NodeEth1CheckDue
import LanternProofs.X86_64.NodeEth1CheckDue

namespace Lantern.X86_64.lantern_node_eth1_check_due

abbrev machine := Lantern.X86_64.NodeEth1CheckDue.machine
abbrev stepBound := Lantern.X86_64.NodeEth1CheckDue.stepBound

theorem equal : Lantern.Reference.NodeEth1CheckDue.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.NodeEth1CheckDue.equal

theorem publicTrace : Lantern.Reference.NodeEth1CheckDue.spec.PublicTrace machine :=
  Lantern.X86_64.NodeEth1CheckDue.publicTrace

theorem controlTrace : Lantern.Reference.NodeEth1CheckDue.ControlTrace machine
    Lantern.X86_64.NodeEth1CheckDue.controlExecution :=
  Lantern.X86_64.NodeEth1CheckDue.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeEth1CheckDue.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.NodeEth1CheckDue.nonVacuity

end Lantern.X86_64.lantern_node_eth1_check_due

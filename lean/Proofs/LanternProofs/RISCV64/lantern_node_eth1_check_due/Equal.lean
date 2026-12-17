import LanternReference.NodeEth1CheckDue
import LanternProofs.RISCV64.NodeEth1CheckDue

noncomputable section

namespace Lantern.RISCV64.lantern_node_eth1_check_due

abbrev machine := Lantern.RISCV64.NodeEth1CheckDue.machine
abbrev stepBound := Lantern.RISCV64.NodeEth1CheckDue.stepBound

theorem equal : Lantern.Reference.NodeEth1CheckDue.spec.Equal .riscv64 stepBound machine :=
  Lantern.RISCV64.NodeEth1CheckDue.equal

theorem publicTrace : Lantern.Reference.NodeEth1CheckDue.spec.PublicTrace machine :=
  Lantern.RISCV64.NodeEth1CheckDue.publicTrace

theorem controlTrace : Lantern.Reference.NodeEth1CheckDue.ControlTrace machine
    Lantern.RISCV64.NodeEth1CheckDue.controlExecution :=
  Lantern.RISCV64.NodeEth1CheckDue.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeEth1CheckDue.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.RISCV64.NodeEth1CheckDue.nonVacuity

end Lantern.RISCV64.lantern_node_eth1_check_due

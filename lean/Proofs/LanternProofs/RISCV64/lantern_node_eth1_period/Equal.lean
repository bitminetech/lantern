import LanternReference.NodeEth1Period
import LanternProofs.RISCV64.NodeEth1Period

noncomputable section

namespace Lantern.RISCV64.lantern_node_eth1_period

abbrev machine := Lantern.RISCV64.NodeEth1Period.machine
abbrev stepBound := Lantern.RISCV64.NodeEth1Period.stepBound

theorem equal : Lantern.Reference.NodeEth1Period.spec.Equal .riscv64 stepBound machine :=
  Lantern.RISCV64.NodeEth1Period.equal

theorem publicTrace : Lantern.Reference.NodeEth1Period.spec.PublicTrace machine :=
  Lantern.RISCV64.NodeEth1Period.publicTrace

theorem controlTrace : Lantern.Reference.NodeEth1Period.ControlTrace machine
    Lantern.RISCV64.NodeEth1Period.controlExecution :=
  Lantern.RISCV64.NodeEth1Period.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeEth1Period.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.RISCV64.NodeEth1Period.nonVacuity

end Lantern.RISCV64.lantern_node_eth1_period

import LanternReference.NodeEth1BlockDrop
import LanternProofs.RISCV64.NodeEth1BlockDrop

noncomputable section

namespace Lantern.RISCV64.lantern_node_eth1_block_drop

abbrev machine := Lantern.RISCV64.NodeEth1BlockDrop.machine
abbrev stepBound := Lantern.RISCV64.NodeEth1BlockDrop.stepBound

theorem equal : Lantern.Reference.NodeEth1BlockDrop.spec.Equal .riscv64 stepBound machine :=
  Lantern.RISCV64.NodeEth1BlockDrop.equal

theorem publicTrace : Lantern.Reference.NodeEth1BlockDrop.spec.PublicTrace machine :=
  Lantern.RISCV64.NodeEth1BlockDrop.publicTrace

theorem controlTrace : Lantern.Reference.NodeEth1BlockDrop.ControlTrace machine
    Lantern.RISCV64.NodeEth1BlockDrop.controlExecution :=
  Lantern.RISCV64.NodeEth1BlockDrop.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeEth1BlockDrop.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.RISCV64.NodeEth1BlockDrop.nonVacuity

end Lantern.RISCV64.lantern_node_eth1_block_drop

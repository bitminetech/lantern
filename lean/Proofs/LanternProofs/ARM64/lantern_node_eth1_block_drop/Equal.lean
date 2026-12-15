import LanternReference.NodeEth1BlockDrop
import LanternProofs.ARM64.NodeEth1BlockDrop

namespace Lantern.ARM64.lantern_node_eth1_block_drop

abbrev machine := Lantern.ARM64.NodeEth1BlockDrop.machine
abbrev stepBound := Lantern.ARM64.NodeEth1BlockDrop.stepBound

theorem equal : Lantern.Reference.NodeEth1BlockDrop.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.NodeEth1BlockDrop.equal

theorem publicTrace : Lantern.Reference.NodeEth1BlockDrop.spec.PublicTrace machine :=
  Lantern.ARM64.NodeEth1BlockDrop.publicTrace

theorem controlTrace : Lantern.Reference.NodeEth1BlockDrop.ControlTrace machine
    Lantern.ARM64.NodeEth1BlockDrop.controlExecution :=
  Lantern.ARM64.NodeEth1BlockDrop.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeEth1BlockDrop.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.NodeEth1BlockDrop.nonVacuity

end Lantern.ARM64.lantern_node_eth1_block_drop

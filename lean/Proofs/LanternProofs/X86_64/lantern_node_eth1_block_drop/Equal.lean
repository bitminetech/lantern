import LanternReference.NodeEth1BlockDrop
import LanternProofs.X86_64.NodeEth1BlockDrop

namespace Lantern.X86_64.lantern_node_eth1_block_drop

abbrev machine := Lantern.X86_64.NodeEth1BlockDrop.machine
abbrev stepBound := Lantern.X86_64.NodeEth1BlockDrop.stepBound

theorem equal : Lantern.Reference.NodeEth1BlockDrop.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.NodeEth1BlockDrop.equal

theorem publicTrace : Lantern.Reference.NodeEth1BlockDrop.spec.PublicTrace machine :=
  Lantern.X86_64.NodeEth1BlockDrop.publicTrace

theorem controlTrace : Lantern.Reference.NodeEth1BlockDrop.ControlTrace machine
    Lantern.X86_64.NodeEth1BlockDrop.controlExecution :=
  Lantern.X86_64.NodeEth1BlockDrop.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeEth1BlockDrop.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.NodeEth1BlockDrop.nonVacuity

end Lantern.X86_64.lantern_node_eth1_block_drop

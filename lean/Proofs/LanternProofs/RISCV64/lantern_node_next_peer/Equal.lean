import LanternReference.NodeNextPeer
import LanternProofs.RISCV64.NodeNextPeer

noncomputable section

namespace Lantern.RISCV64.lantern_node_next_peer

abbrev machine := Lantern.RISCV64.NodeNextPeer.machine
abbrev stepBound := Lantern.RISCV64.NodeNextPeer.stepBound

theorem equal : Lantern.Reference.NodeNextPeer.spec.Equal .riscv64 stepBound machine :=
  Lantern.RISCV64.NodeNextPeer.equal

theorem publicTrace : Lantern.Reference.NodeNextPeer.spec.PublicTrace machine :=
  Lantern.RISCV64.NodeNextPeer.publicTrace

theorem controlTrace : Lantern.Reference.NodeNextPeer.ControlTrace machine
    Lantern.RISCV64.NodeNextPeer.controlExecution :=
  Lantern.RISCV64.NodeNextPeer.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeNextPeer.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.RISCV64.NodeNextPeer.nonVacuity

end Lantern.RISCV64.lantern_node_next_peer

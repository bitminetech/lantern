import LanternReference.NodePeerRoom
import LanternProofs.RISCV64.NodePeerRoom

noncomputable section

namespace Lantern.RISCV64.lantern_node_peer_room

abbrev machine := Lantern.RISCV64.NodePeerRoom.machine
abbrev stepBound := Lantern.RISCV64.NodePeerRoom.stepBound

theorem equal : Lantern.Reference.NodePeerRoom.spec.Equal .riscv64 stepBound machine :=
  Lantern.RISCV64.NodePeerRoom.equal

theorem publicTrace : Lantern.Reference.NodePeerRoom.spec.PublicTrace machine :=
  Lantern.RISCV64.NodePeerRoom.publicTrace

theorem controlTrace : Lantern.Reference.NodePeerRoom.ControlTrace machine
    Lantern.RISCV64.NodePeerRoom.controlExecution :=
  Lantern.RISCV64.NodePeerRoom.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodePeerRoom.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.RISCV64.NodePeerRoom.nonVacuity

end Lantern.RISCV64.lantern_node_peer_room
